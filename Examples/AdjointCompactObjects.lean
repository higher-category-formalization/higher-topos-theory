module

import all HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FiberInitialSectionAdjunction
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
The inclusion of the initial vertex of the walking arrow is left adjoint
to the projection to the point. The compactness of its image applies to
the colimit of the identity diagram of the walking arrow, including its
nondegenerate edge.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.AdjointCompactObjects

noncomputable section

private abbrev C : SSet.{0} := Δ[0]
private abbrev D : SSet.{0} := Δ[1]
private abbrev includeInitial : C ⟶ D := stdSimplex.δ (1 : Fin 2)
private abbrev project : D ⟶ C := stdSimplex.isTerminalObj₀.from D
private abbrev pt : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev κ : Cardinal.{0} := Cardinal.aleph0

private local instance : C.Quasicategory := quasicategory_stdSimplex 0
private local instance : D.Quasicategory := quasicategory_stdSimplex 1

private theorem includeInitial_leftAdjoint : IsQuasicategoryLeftAdjoint includeInitial project := by
  have hp := MarkedSSet.isCartesianFibration_toPoint D
  let : InnerFibration project := hp.innerFibration
  apply isQuasicategoryLeftAdjoint_of_fiberInitialSection hp includeInitial
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  intro x
  let v := includeInitial.app (op ⦋0⦌) x
  let d : (Δ[0] : SSet.{0}) ⟶ C := SSet.const (project.app (op ⦋0⦌) v)
  let : IsIso d := by
    rw [stdSimplex.isTerminalObj₀.hom_ext d (𝟙 _)]
    infer_instance
  let e := asIso (pullback.fst project d)
  let y := strictFiberVertex project v rfl
  have hy : e.hom.app (op ⦋0⦌) y = v := strictFiberVertex_fst project v rfl
  have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
    change includeInitial.app (op ⦋0⦌) x = _
    rw [includeInitial, stdSimplex.δ_one_eq_const]
    rfl
  let : (pullback project d).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd project d)
  change LeanFormalizations.Quasicategories.IsInitial _ y
  apply (SimplicialMap.isHInitial_iff_isInitial y).1
  apply (SimplicialMap.isHInitial_iff_of_iso e y).1
  rw [hy, hv]
  exact isHInitial_stdSimplex_zero

private theorem hasColimits (K : SSet.{0}) (p : K ⟶ D) :
    ∃ q : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q := by
  let e := stdSimplex.isoNerve.{0} 1
  have hc := (hasSmallColimits_nerve_iff (U := ULift.{0} (Fin 2))).2 (fun s ↦ by
    by_cases hs : ULift.up (1 : Fin 2) ∈ s
    · exact ⟨ULift.up 1, fun _ _ ↦ Fin.le_last _, fun _ h ↦ h hs⟩
    · refine ⟨ULift.up 0, fun x hx ↦ ?_, fun _ _ ↦ Fin.zero_le _⟩
      have he : x.down = 0 := by
        revert hx
        obtain ⟨i⟩ := x
        fin_cases i
        · exact fun _ ↦ rfl
        · exact fun hm ↦ (hs hm).elim
      exact he.le)
  obtain ⟨q, hq, hColim⟩ := hc K (p ≫ e.hom)
  refine ⟨q ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) q).2 hColim⟩
  change simplicialJoinInl K Δ[0] ≫ q ≫ e.inv = p
  rw [← Category.assoc, hq, Category.assoc, e.hom_inv_id, Category.comp_id]

private def terminalUnder {K X : SSet.{0}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (simplicialUndercategory p) :=
  IsTerminal.ofUniqueHom (fun T ↦
    (simplicialUndercategoryHomEquiv p T).symm ⟨hX.from _, hX.hom_ext _ _⟩) (fun T a ↦ by
      apply (simplicialUndercategoryHomEquiv p T).injective
      apply Subtype.ext
      exact hX.hom_ext _ _)

private theorem isColimitDiagram_of_isTerminal {K X : SSet.{0}} (hX : IsTerminal X)
    (c : simplicialRightCone K ⟶ X) : IsColimitDiagram c := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  change IsInfinityColimit p x
  rw [isInfinityColimit_iff_trivialKanFibrations]
  let f : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory p := SSet.const x
  let I := terminalUnder hX p
  let π := simplicialUndercategoryProjection f
  let : IsIso π := isIso_of_isTerminal (terminalUnder I f) I π
  exact trivialKanFibrations.of_isIso π

private theorem project_continuous : IsSmallKappaContinuous.{0, 0, 0} project κ where
  domain := ⟨inferInstance, Cardinal.isRegular_aleph0, fun {_} _ _ p ↦ hasColimits _ p⟩
  codomain := inferInstance
  preserves_colimit _hK c _ := isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ (c ≫ project)

private theorem point_compact : IsKappaCompactObject.{0, 0, 0} κ pt := by
  refine ⟨⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩, ?_⟩
  · intro K _ _ p
    let c := stdSimplex.isTerminalObj₀.from (simplicialRightCone K)
    exact ⟨c, stdSimplex.isTerminalObj₀.hom_ext _ _,
      isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ c⟩
  intro K _ hK c _
  apply (compactTestCone_iff_geometric pt c).2
  let f := SSet.const (X := C) pt
  let π := simplicialUndercategoryProjection f
  let r := pullback.snd π c
  let : IsIso π := isIso_of_isTerminal (terminalUnder stdSimplex.isTerminalObj₀ f) stdSimplex.isTerminalObj₀ π
  let : IsIso r := inferInstanceAs (IsIso (pullback.snd π c))
  let i := simplicialRightConeDiagram.app K
  let W := simplicialGeometricWeakEquivalences.{0}
  change W (pullback.fst r i)
  apply (W.cancel_right_of_respectsIso _ r).1
  rw [pullback.condition]
  exact W.comp_mem _ _ (W.of_isIso _) (simplicialGeometricWeakEquivalences_of_isWeaklyContractible
    i hK.isWeaklyContractible (isWeaklyContractible_simplicialRightCone K))

theorem compactInitialImage :
    IsKappaCompactObject.{0, 0, 0} κ (includeInitial.app (op ⦋0⦌) pt) :=
  includeInitial_leftAdjoint.isKappaCompactObject_image project_continuous point_compact

/-- The source reduction of the compactness test is exercised on an original
colimit cone whose diagram is the moving identity of the walking arrow. -/
theorem compactInitialImage_on_moving_colimit :
    ∃ c : simplicialRightCone D ⟶ D, simplicialRightConeDiagram.app D ≫ c = 𝟙 D ∧
      IsColimitDiagram c ∧ IsColimitDiagram
        (compactTestCone (includeInitial.app (op ⦋0⦌) pt) c) := by
  obtain ⟨c, hc, hcol⟩ := hasColimits D (𝟙 D)
  let : FunctorToTypes.Small.{0} D := fun _ ↦ inferInstance
  have hK : HigherToposTheory.IsKappaFiltered D κ :=
    HigherToposTheory.isKappaFiltered_of_isFinal Cardinal.isRegular_aleph0 _ isFinal_stdSimplexOne_one
  exact ⟨c, hc, hcol, compactInitialImage.2 hK c hcol⟩

end

end HigherToposTheory.Examples.AdjointCompactObjects
