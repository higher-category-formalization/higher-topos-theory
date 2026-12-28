module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeSimplex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedSliceSimplexReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex

/-! A native coherent tetrahedron witnesses exactly the marked slice
composition at its three faces incident to the marked vertex. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero
open HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 165000

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (a : Index (ObjectClass.split J X))

private abbrev N := SimplicialNerve (KanIndex (ObjectClass.split J X))

private def raiseMarkedTetrahedron (s : (N (J := J) (X := X)) _⦋3⦌) :
    (Δ[3] : SSet.{u+2}) ⟶ largeComparisonIndex J X :=
  SSet.yonedaEquiv.symm (ULift.up (SSet.opObjEquiv.symm s))

private theorem raiseMarkedTetrahedron_face (s : (N (J := J) (X := X)) _⦋3⦌) (i : Fin 4)
    (e : (coherentMarkedSlice a) _⦋1⦌)
    (h : (N (J := J) (X := X)).δ i.rev s = nativeMarkedSimplex a 1 e) :
    stdSimplex.δ i ≫ raiseMarkedTetrahedron s = (markedSliceSimplexChart (originalLiftedStage a) 1 e).val := by
  apply SSet.yonedaEquiv.injective
  apply ULift.down_injective
  apply SSet.opObjEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, raiseMarkedTetrahedron, Equiv.apply_symm_apply]
  change SSet.opObjEquiv ((N (J := J) (X := X)).op.δ i (SSet.opObjEquiv.symm s)) = _
  have hs := SSet.op_δ (N (J := J) (X := X)) i (SSet.opObjEquiv.symm s)
  exact (congrArg SSet.opObjEquiv hs).trans h

/-- Composition readback after the actual universe lift and opposite. -/
theorem originalMarkedSlice_comp_of_nativeTetrahedron
    {x y z : (coherentMarkedSlice a) _⦋0⦌} (f : Edge x y) (g : Edge y z) (h : Edge x z)
    (s : (N (J := J) (X := X)) _⦋3⦌)
    (hf : (N (J := J) (X := X)).δ 0 s = nativeMarkedSimplex a 1 f.edge)
    (hg : (N (J := J) (X := X)).δ 2 s = nativeMarkedSimplex a 1 g.edge)
    (hh : (N (J := J) (X := X)).δ 1 s = nativeMarkedSimplex a 1 h.edge) :
    HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g = HomotopyCategory.homMk h := by
  let T := raiseMarkedTetrahedron s
  have Hf := raiseMarkedTetrahedron_face a s 3 f.edge hf
  have Hg := raiseMarkedTetrahedron_face a s 1 g.edge hg
  have Hh := raiseMarkedTetrahedron_face a s 2 h.edge hh
  have hT : head 2 ≫ T = SSet.const (originalLiftedStage a) := by
    change head 2 ≫ raiseMarkedTetrahedron s = _
    rw [← head_face_three, Category.assoc, Hf]
    exact (markedSliceSimplexChart (originalLiftedStage a) 1 f.edge).property
  exact markedSlice_comp_of_tetrahedron (originalLiftedStage a) f g h T hT Hf Hg Hh

end
end HigherToposTheory.HoyoisEquivalenceRecognition
