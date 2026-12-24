module

import all HigherToposTheory.Chapter5.IndCompactMappingSpaces
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherToposTheory.Chapter5.KappaSmallLimitsOfSmallSpaces
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-! The original walking arrow in the Ind compactness criterion. Its
nondegenerate arrow induces an actual point of the forward right mapping
space. The independent cardinal rank lies above the source universe. -/

open CategoryTheory Opposite SSet HigherToposTheory.IndCompactMappingSpaces
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.IndCompactMappingSpaces

noncomputable section

private abbrev C : SSet.{0} := Δ[1]
private abbrev κ : Cardinal.{2} := Cardinal.aleph0
private abbrev τ : Cardinal.{2} := Order.succ κ
private instance : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
private instance : Fact τ.IsRegular := ⟨Cardinal.isRegular_succ le_rfl⟩
private theorem hτ : Cardinal.aleph0 < τ := Order.lt_succ _
private theorem hSharp : HasSharpCardinalBound κ τ := by
  intro a ha b hb
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hb
  exact Cardinal.power_nat_le_max.trans_lt (max_lt ha hτ)
private theorem hC : IsKappaSmall C τ := hasCardinalLT_of_finite C.N τ hτ.le

private abbrev a : C _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
private abbrev b : C _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
private abbrev j := printedIndYoneda C (Fact.out : κ.IsRegular)
private abbrev ja := printedIndYonedaVertex (Fact.out : κ.IsRegular) a
private abbrev jb := printedIndYonedaVertex (Fact.out : κ.IsRegular) b

private def liftedArrow : ((SSet.uliftFunctor.{1,0}).obj C).Edge (ULift.up a) (ULift.up b) :=
  let e := ArrowHomotopyComparison.intervalEdge.{0}
  Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)

private def movingMappingPoint : (LeanFormalizations.Quasicategories.rightMappingSpace ja jb) _⦋0⦌ :=
  (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv ja jb).symm (liftedArrow.map j)

example : (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv ja jb movingMappingPoint).edge =
    j.app (op ⦋1⦌) (ULift.up ArrowHomotopyComparison.intervalEdge.{0}.edge) := by
  rw [show LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv ja jb movingMappingPoint =
      liftedArrow.map j from Equiv.apply_symm_apply _ _]
  rfl

example : a ≠ b := by
  intro h
  have e : (0 : Fin 2) = 1 := SSet.stdSimplex.obj₀Equiv.symm.injective h
  exact (by decide : (0 : Fin 2) ≠ 1) e

private theorem compact_jb : IsKappaCompactObject.{1,2,0} τ jb :=
  indYoneda_isKappaCompactObject Fact.out hSharp b

example : ∃ (M : KanCat.{1}) (g : M.obj ⟶ LeanFormalizations.Quasicategories.rightMappingSpace ja jb),
    IsKappaSmall M.obj τ ∧ SimplicialMap.IsCategoricalEquivalence g :=
  (printedInd_isKappaCompact_iff_representableMappingSpaces_cardinalSmall hτ hSharp hC jb).1 compact_jb a

private theorem smallMappingIntoJb (x : C _⦋0⦌) :
    ∃ (M : KanCat.{1}) (g : M.obj ⟶ LeanFormalizations.Quasicategories.rightMappingSpace
        (printedIndYonedaVertex (Fact.out : κ.IsRegular) x) jb),
      IsKappaSmall M.obj τ ∧ SimplicialMap.IsCategoricalEquivalence g := by
  let hκ : κ.IsRegular := Fact.out
  let R := LeanFormalizations.Quasicategories.rightMappingSpace (printedIndYonedaVertex hκ x) jb
  let : R.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  obtain ⟨Q, hQ, ⟨e⟩⟩ := isEssentiallyCardinalSmallSpace_printedIndYonedaEvaluation hκ hτ hC x b
  obtain ⟨f⟩ := nonempty_indEvaluation_rightMappingIso hκ x jb
  let Y := (SSet.uliftFunctor.{1,0}).obj Q.obj
  let : Q.obj.KanComplex := Q.property
  let : Y.KanComplex := kanComplex_ulift _
  obtain ⟨g, hg⟩ := surjective_map_into_kan_of_geometric_localization
    toKanHomotopyCategory (e.hom ≫ f.hom)
  let : IsIso (toKanHomotopyCategory.map g) :=
    hg.symm ▸ inferInstanceAs (IsIso (e.hom ≫ f.hom))
  have hEquiv : SSet.categoricalEquivalences g :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance)
  exact ⟨⟨Y, inferInstance⟩, g, (CardinalBoundedSections.kappaSmall_ulift_iff hτ).2 hQ,
    .of_categoricalEquivalences _ hEquiv⟩

example : IsKappaCompactObject.{1,2,0} τ jb :=
  (printedInd_isKappaCompact_iff_representableMappingSpaces_cardinalSmall hτ hSharp hC jb).2 smallMappingIntoJb

end
end HigherToposTheory.Examples.IndCompactMappingSpaces
