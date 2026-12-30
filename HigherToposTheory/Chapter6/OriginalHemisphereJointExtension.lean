module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointTransport

/-!
# Extension of the universal strict probe over the joint cone

HTT Remark 6.5.1.5, p. 660. Compare the two maps out of the full
mapping space into the strict source. The extension is constructed by
lifting at the cone apex, not by assuming a limit property.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem jointGlue_apex {D : SSet.{u}} {x y : D _⦋0⦌} (e : Edge x y) (i : ℕ)
    {T : SSet.{u}} (v : T ⟶ fatEvaluatedSource e i) :
    fatJoinInl _ _ ≫ jointGlue e i v = v ≫ jointApex e i := by
  let w := (fatOvercategoryHomEquiv _ _).symm ⟨_, jointGlue_base e i v⟩
  calc
    _ = w ≫ fatOvercategoryProjection _ := by
      rw [fatOvercategoryProjection_homEquiv, show w = _ from rfl, Equiv.apply_symm_apply]
    _ = _ := by rw [← jointConeIso_apex, ← Category.assoc, jointConeIso, jointGlue_split]

open BifibrantSliceMappingComparison BifibrantSliceNerve KanSliceBaseChange SplitUniverseQuillen

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)

private abbrev jointInitialCone := jointGlue (jointChartEdge p q J) i (jointStart p q i J)

private theorem jointInitialCone_apex :
    fatJoinInl _ _ ≫ jointInitialCone p q i J = pointClass (chartVertex J (universalSource p q i)) := by
  rw [jointInitialCone, jointGlue_apex, jointStart, jointFixedComparison, pullback.lift_fst,
    Category.assoc, jointProductFamily_apex, SSet.comp_const]

private abbrev jointApexRestriction :=
  fatOvercategoryFiberRestrictTo (jointInitialCone p q i J) (fatJoinInl _ _)
    _ (jointInitialCone_apex p q i J) (pointClass (chartVertex J A))

variable [D.Quasicategory]

private theorem jointApexRestriction_trivial : trivialKanFibrations (jointApexRestriction p q A i J) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  have : Mono (fatJoinInl (Δ[0] : SSet.{u+1}) (jointShape i)) :=
    ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact rlp_fatOvercategoryFiberRestrict_of_leftAnodyne _
    (leftAnodyneExtensions_fatLeftConeApex _) _ _ _ _

/-- Extend the entire strict mapping space over the initial joint cone. -/
private def jointLongLift : largeHom A (universalSource p q i) ⟶
    fatOvercategoryFiber (jointInitialCone p q i J) (pointClass (chartVertex J A)) :=
  fixedPointFamily J A (universalSource p q i) ≫
    (exists_section_of_trivialKanFibrations (jointApexRestriction_trivial p q A i J)).choose

theorem jointLongLift_apex :
    jointLongLift p q A i J ≫ jointApexRestriction p q A i J =
      fixedPointFamily J A (universalSource p q i) := by
  rw [jointLongLift, Category.assoc,
    (exists_section_of_trivialKanFibrations (jointApexRestriction_trivial p q A i J)).choose_spec,
    Category.comp_id]

/-- The apex comparison detects the extension before restricting to the base. -/
theorem jointLongLift_isIso (hJ : categoricalEquivalences J) :
    IsIso (toKanHomotopyCategory.map (jointLongLift p q A i J)) := by
  have := kanComplex_fatOvercategoryFiber (jointInitialCone p q i J) (pointClass (chartVertex J A))
  have := kanComplex_fatOvercategoryFiber (pointClass (chartVertex J (universalSource p q i)))
    (pointClass (chartVertex J A))
  have := Chapter5.ArrowLimits.isIso_toKanHomotopyCategory_of_trivialKan _
    (jointApexRestriction_trivial p q A i J)
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (jointApexRestriction p q A i J)),
    ← Functor.map_comp, jointLongLift_apex]
  exact fixedPointFamily_isIso J A _ hJ

private abbrev jointLongComparison :=
  L.map (jointMapping p q A i) ≫ jointFixedComparison p q A i J

/-- Comparison obtained by applying the two strict projections, at the
same large Hom and the same fixed apex as the lifted cone restriction. -/
theorem jointLongComparison_isIso (hJ : categoricalEquivalences J) :
    IsIso (toKanHomotopyCategory.map (jointLongComparison p q A i J)) := by
  have h : IsIso (toKanHomotopyCategory.map (L.map (jointMapping p q A i))) := by
    have : (sliceEnrichedMapping A.val (universalSource p q i).val).KanComplex :=
      kanSliceMappingKan Z A _
    have : (sliceEnrichedMapping A.val (jointProduct p q i).val).KanComplex := kanSliceMappingKan Z A _
    have := jointKan A (universalSource p q i)
    have := jointKan A (jointProduct p q i)
    rw [isIso_toKanHomotopyCategory_map_iff_of_kan, homotopyInverse_ulift_iff,
      ← isIso_toKanHomotopyCategory_map_iff_of_kan]
    exact Chapter5.ArrowLimits.isIso_toKanHomotopyCategory_of_trivialKan _
      (jointMapping_trivialKanFibrations p q A i)
  have := jointFixedComparison_isIso p q A i J hJ
  rw [jointLongComparison, Functor.map_comp]
  infer_instance

private abbrev jointLongTest := jointExtensionMap (jointChartEdge p q J) i
  (jointStart p q i J) (chartVertex J A)

/-- The initial test can be made on the actual lift of the full strict Hom. -/
theorem jointLongTest_iff (hJ : categoricalEquivalences J) :
    IsIso (toKanHomotopyCategory.map (jointLongTest p q A i J)) ↔
      IsIso (toKanHomotopyCategory.map (jointLongLift p q A i J ≫ jointLongTest p q A i J)) := by
  have := jointLongLift_isIso p q A i J hJ
  rw [Functor.map_comp, isIso_comp_left_iff]

omit [D.Quasicategory] in
private theorem jointLongComparison_family :
    jointLongComparison p q A i J ≫ pullback.fst _ _ = jointSourceFamily p q A i J := by
  have h := jointProductFamily_apply p q A i J (𝟙 _)
  rw [Category.id_comp] at h
  rw [jointLongComparison, Category.assoc, jointFixedComparison, pullback.lift_fst]
  exact h

section Extension

variable {K B C T : SSet.{u}} {r : B ⟶ C} {a : C _⦋0⦌}

private abbrev jointConeOf (m : T ⟶ fatOvercategoryFiber r (pointClass a)) :=
  (fatOvercategoryHomEquiv _ _ (m ≫ pullback.fst _ _)).val

private theorem jointConeOf_restrict (m : T ⟶ fatOvercategoryFiber r (pointClass a))
    (j : K ⟶ B) (d : K ⟶ C) (h : j ≫ r = d) :
    jointConeOf (m ≫ fatOvercategoryFiberRestrictTo r j d h (pointClass a)) =
      fatJoin.map (𝟙 T) j ≫ jointConeOf m := by
  rw [jointConeOf, Category.assoc, fatOvercategoryFiberRestrictTo, kanPullbackMapOver,
    pullback.lift_fst, ← Category.assoc]
  exact fatRestrict_probe j h _

private theorem jointConeOf_ext {m n : T ⟶ fatOvercategoryFiber r (pointClass a)}
    (h : jointConeOf m = jointConeOf n) : m = n := by
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (fatOvercategoryHomEquiv _ _).injective (Subtype.ext h)

end Extension

/-- The short face of the constructed extension, as an actual fat cone. -/
theorem jointLongLift_face :
    fatJoin.map (𝟙 _) (fatJoinInl _ _) ≫ jointConeOf (jointLongLift p q A i J) =
      jointConeOf (fixedPointFamily J A (universalSource p q i)) := by
  rw [← jointLongLift_apex p q A i J, jointApexRestriction, jointConeOf_restrict]

/-- A computation of the opposite face suffices. One may use *any* extension
with the same apex face: it need not agree with the chosen lift on the nose. -/
theorem jointLongTest_of_faces (hJ : categoricalEquivalences J)
    (m : largeHom A (universalSource p q i) ⟶
      fatOvercategoryFiber (jointInitialCone p q i J) (pointClass (chartVertex J A)))
    (hs : fatJoin.map (𝟙 _) (fatJoinInl _ _) ≫ jointConeOf m =
      jointConeOf (fixedPointFamily J A (universalSource p q i)))
    (hl : fatJoin.map (𝟙 _) (fatJoinInr _ _) ≫ jointConeOf m =
      jointGlue (jointChartEdge p q J) i (jointSourceFamily p q A i J)) :
    IsIso (toKanHomotopyCategory.map (jointLongTest p q A i J)) := by
  have ha : m ≫ jointApexRestriction p q A i J = fixedPointFamily J A (universalSource p q i) := by
    apply jointConeOf_ext
    rw [jointApexRestriction, jointConeOf_restrict, hs]
  have hm : toKanHomotopyCategory.map m = toKanHomotopyCategory.map (jointLongLift p q A i J) := by
    have := kanComplex_fatOvercategoryFiber (jointInitialCone p q i J) (pointClass (chartVertex J A))
    have := kanComplex_fatOvercategoryFiber (pointClass (chartVertex J (universalSource p q i)))
      (pointClass (chartVertex J A))
    have := Chapter5.ArrowLimits.isIso_toKanHomotopyCategory_of_trivialKan _
      (jointApexRestriction_trivial p q A i J)
    apply (cancel_mono (toKanHomotopyCategory.map (jointApexRestriction p q A i J))).mp
    rw [← Functor.map_comp, ← Functor.map_comp, ha, jointLongLift_apex]
  have hb : m ≫ jointLongTest p q A i J = jointLongComparison p q A i J := by
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [jointLongComparison_family, jointLongTest, jointExtensionMap, ← Category.assoc,
      Category.assoc]
    simp only [jointConeFiberIso, kanPullbackMapOver, pullback.lift_fst, ← Category.assoc]
    let e := jointChartEdge p q J
    have h := jointConeOf_restrict m (fatJoinInr _ _) _ (jointGlue_base e i (jointStart p q i J))
    rw [hl] at h
    have hh := (fatOvercategoryHomEquiv _ _).symm_apply_eq.mpr
      (Subtype.ext h.symm : (⟨_, jointGlue_base e i (jointSourceFamily p q A i J)⟩ : _)
        = (fatOvercategoryHomEquiv _ _ _))
    rw [← hh]
    exact jointGlue_split _ _ _
  rw [jointLongTest_iff p q A i J hJ, Functor.map_comp, ← hm, ← Functor.map_comp, hb]
  exact jointLongComparison_isIso p q A i J hJ

end

end HigherToposTheory.RelativeHomotopyBoundary
