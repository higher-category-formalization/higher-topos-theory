module

import all HigherToposTheory.Chapter5.TauCompactSmallLimits
import all HigherToposTheory.Chapter5.IndCompactMappingSpaces
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-! The walking-arrow diagram in the double opposite of its actual Ind
quasicategory. The rank lives in a larger universe than the source and the
actual limiting cone is carried into the compact full subcategory. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.IndCompactMappingSpaces HigherToposTheory.TauCompactSmallLimits
open scoped Simplicial

namespace HigherToposTheory.Examples.TauCompactSmallLimits

noncomputable section

private abbrev C : SSet.{0} := Δ[1]
private abbrev κ : Cardinal.{2} := Cardinal.aleph0
private abbrev A : SSet.{1} := indObjects C κ
private abbrev τ0 : Cardinal.{2} := max Cardinal.aleph0 (Cardinal.lift.{2} (Cardinal.mk A.N))
private abbrev τ : Cardinal.{2} := Order.succ τ0
private instance : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
private instance : Fact τ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_left _ _)⟩
private theorem hτ : Cardinal.aleph0 < τ := (le_max_left _ _).trans_lt (Order.lt_succ _)
private theorem hSharp : HasSharpCardinalBound κ τ := by
  intro a ha b hb
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hb
  exact Cardinal.power_nat_le_max.trans_lt (max_lt ha hτ)

private theorem smallAmbient : IsKappaSmall A τ := by
  change Cardinal.lift.{2} (Cardinal.mk A.N) < Cardinal.lift.{1} τ
  simp

private abbrev J : SSet.{1} := Δ[1]
private abbrev K : SSet.{1} := J.op
private instance : FunctorToTypes.Small.{0} K := by
  intro d
  change Small.{0} (J.obj d)
  infer_instance

private theorem hK : IsKappaSmall K κ := by
  have hJ : IsKappaSmall J κ := hasCardinalLT_of_finite J.N κ le_rfl
  exact hJ.of_mono (stdSimplex.opIso.{1} ⦋1⦌).hom

private abbrev j := printedIndYoneda C (Fact.out : κ.IsRegular)
private abbrev arrow : J ⟶ A := (uliftStdIso.{0,1} ⦋1⦌).inv ≫ j
private abbrev B := A.op.op
private instance : A.op.Quasicategory := quasicategory_op
private instance : B.Quasicategory := quasicategory_op
private abbrev eA : B ≅ A := opFunctorCompOpFunctorIso.app A
private abbrev present : A ⟶ B := eA.inv
private theorem hPresent : SimplicialMap.IsCategoricalEquivalence present :=
  .of_categoricalEquivalences _ (SSet.categoricalEquivalences.of_isIso eA.inv)

private theorem compactSubcategoryModel :
    ∃ (M : SSet.{1}) (p : M ⟶ (kappaCompactFullSubcategory.{1,2,0} B κ).toSSet),
      M.Quasicategory ∧ IsKappaSmall M τ ∧ SimplicialMap.IsCategoricalEquivalence p := by
  let M := kappaCompactFullSubcategory.{1,2,0} B κ
  exact ⟨M.toSSet, 𝟙 _, inferInstance, (smallAmbient.of_mono eA.hom).of_mono M.ι,
    .of_categoricalEquivalences _ (SSet.categoricalEquivalences.id_mem _)⟩

private abbrev eJ : J.op.op ≅ J := opFunctorCompOpFunctorIso.app J
private abbrev reverseArrow : J ⟶ A.op := (stdSimplex.opIso.{1} ⦋1⦌).inv ≫ opFunctor.map arrow
private abbrev baseChange : K ≅ (SSet.uliftFunctor.{1,0}).obj C :=
  opFunctor.mapIso (stdSimplex.opIso.{1} ⦋1⦌).symm ≪≫ eJ ≪≫ (uliftStdIso.{0,1} ⦋1⦌).symm
private abbrev diagram : K ⟶ A := baseChange.hom ≫ j

private theorem diagram_def : opFunctor.map reverseArrow ≫ eA.hom = diagram := by
  dsimp only [reverseArrow, diagram, baseChange, Iso.trans_hom]
  rw [opFunctor.map_comp, Category.assoc]
  have h := opFunctorCompOpFunctorIso.hom.naturality arrow
  change opFunctor.map (opFunctor.map arrow) ≫ eA.hom = eJ.hom ≫ arrow at h
  rw [h]
  simp only [Category.assoc, Functor.mapIso_hom, Iso.symm_hom, arrow]

private theorem originalLimitExists :
    ∃ q : simplicialLeftCone K ⟶ A, simplicialLeftConeDiagram.app K ≫ q = diagram ∧ IsLimitDiagram q := by
  obtain ⟨c, hBase, hCol⟩ := exists_isColimitDiagram_stdSimplex 1 reverseArrow
  let q := oppositeCoconeDiagram c ≫ eA.hom
  have hq : IsLimitDiagram q :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso eA.hom)
      (oppositeCoconeDiagram c)).2 ((isColimitDiagram_iff_isLimitDiagram_opposite c).1 hCol)
  have hqBase : simplicialLeftConeDiagram.app K ≫ q = diagram := by
    change simplicialJoinInr (Δ[0] : SSet.{1}) K ≫ (oppositeCoconeDiagram c ≫ eA.hom) = diagram
    rw [← Category.assoc, oppositeCoconeDiagram_restrict, hBase, diagram_def]
  exact ⟨q, hqBase, hq⟩

private theorem baseCompact (x : K _⦋0⦌) : IsKappaCompactObject.{1,2,0} τ (diagram.app (op ⦋0⦌) x) := by
  change IsKappaCompactObject.{1,2,0} τ
    (printedIndYonedaVertex (Fact.out : κ.IsRegular) ((baseChange.hom.app (op ⦋0⦌) x).down))
  exact indYoneda_isKappaCompactObject Fact.out hSharp _

private abbrev v0 : C _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
private abbrev v1 : C _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1

private theorem noReverseEdge (e : ((SSet.uliftFunctor.{1,0}).obj C).Edge (ULift.up v1) (ULift.up v0)) : False := by
  have e0 : e.edge.down (0 : Fin 2) = 1 := by
    have h := congrArg (fun z ↦ SSet.stdSimplex.obj₀Equiv.{0} z.down) e.src_eq
    change e.edge.down (0 : Fin 2) = 1 at h
    exact h
  have e1 : e.edge.down (1 : Fin 2) = 0 := by
    have h := congrArg (fun z ↦ SSet.stdSimplex.obj₀Equiv.{0} z.down) e.tgt_eq
    change e.edge.down (1 : Fin 2) = 0 at h
    exact h
  have h : e.edge.down (0 : Fin 2) ≤ e.edge.down (1 : Fin 2) :=
    e.edge.down.down.toOrderHom.monotone (by decide)
  rw [e0, e1] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

private theorem vertices_distinct : j.app (op ⦋0⦌) (ULift.up v0) ≠ j.app (op ⦋0⦌) (ULift.up v1) := by
  intro h
  let : ((SSet.uliftFunctor.{1,0}).obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have hj := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap j).1
    (printedIndYoneda_isFullyFaithful C (Fact.out : κ.IsRegular)) (ULift.up v1) (ULift.up v0)
  obtain ⟨g, _, _⟩ := hj
  let e : A.Edge (j.app (op ⦋0⦌) (ULift.up v1)) (j.app (op ⦋0⦌) (ULift.up v0)) :=
    h ▸ SSet.Edge.id (j.app (op ⦋0⦌) (ULift.up v0))
  let r := (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).symm e
  exact noReverseEdge (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _ (g.app (op ⦋0⦌) r))

private theorem movingDiagram : ∃ x y : K _⦋0⦌, diagram.app (op ⦋0⦌) x ≠ diagram.app (op ⦋0⦌) y := by
  refine ⟨baseChange.inv.app (op ⦋0⦌) (ULift.up v0), baseChange.inv.app (op ⦋0⦌) (ULift.up v1), ?_⟩
  change (baseChange.inv ≫ baseChange.hom ≫ j).app (op ⦋0⦌) (ULift.up v0) ≠
    (baseChange.inv ≫ baseChange.hom ≫ j).app (op ⦋0⦌) (ULift.up v1)
  rw [Iso.inv_hom_id_assoc]
  exact vertices_distinct

example : ∃ (q : simplicialLeftCone K ⟶ B)
    (r : simplicialLeftCone K ⟶ (kappaCompactFullSubcategory.{1,2,0} B τ).toSSet),
    simplicialLeftConeDiagram.app K ≫ q = diagram ≫ present ∧ IsLimitDiagram q ∧
    (∃ x y : K _⦋0⦌, (diagram ≫ present).app (op ⦋0⦌) x ≠ (diagram ≫ present).app (op ⦋0⦌) y) ∧
    r ≫ (kappaCompactFullSubcategory.{1,2,0} B τ).ι = q ∧ IsLimitDiagram r ∧
    IsKappaCompactObject.{1,2,0} τ (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)) := by
  obtain ⟨p, hpBase, hp⟩ := originalLimitExists
  let q := p ≫ present
  have hBase : simplicialLeftConeDiagram.app K ≫ q = diagram ≫ present := by
    rw [← Category.assoc, hpBase]
  have hq := (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hPresent p).2 hp
  have hb (k : K _⦋0⦌) : IsKappaCompactObject.{1,2,0} τ
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k) := by
    rw [hBase]
    exact isKappaCompactObject_map_of_categoricalEquivalence hPresent (baseCompact k)
  obtain ⟨r, hr, hrLim⟩ := exists_limitCone_in_tauCompactFullSubcategory
    hτ hSharp present hPresent compactSubcategoryModel hK q hq hb
  obtain ⟨x, y, hxy⟩ := movingDiagram
  have hMoving : (diagram ≫ present).app (op ⦋0⦌) x ≠ (diagram ≫ present).app (op ⦋0⦌) y :=
    fun h ↦ hxy (injective_of_mono (present.app (op ⦋0⦌)) h)
  exact ⟨q, r, hBase, hq, ⟨x, y, hMoving⟩, hr, hrLim,
    isKappaCompactObject_limit_of_kappaAccessiblePresentation
      hτ hSharp present hPresent compactSubcategoryModel hK q hq hb⟩

end
end HigherToposTheory.Examples.TauCompactSmallLimits
