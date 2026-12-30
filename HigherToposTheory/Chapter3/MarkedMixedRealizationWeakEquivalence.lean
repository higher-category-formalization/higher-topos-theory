module

public import HigherToposTheory.Chapter3.MarkedMixedRealizationCylinder
public import HigherToposTheory.Chapter3.MarkedMixedRealizationTrivial
import all HigherToposTheory.Chapter3.MarkedMixedRealizationTrivial

public section

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {P : SSet.{u} ⥤ MarkedSSet.{u}} {Q : MarkedSSet.{u} ⥤ SSet.{u}}
  [ModelCategory MarkedSSet.{u}]
  (adj : P ⊣ Q)
  (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences.{u})
  (hP : ∀ n : ℕ, cofibrations (P.map (SSet.boundary n).ι))

private abbrev R := mixedMarkedRealization (stdSimplex ⋙ P)

include adj hC hW hP in
/-- Realization by the specified marked weights preserves every rowwise
geometric weak equivalence. The two inclusions into the actual
mapping cylinder supply rowwise anodyne comparisons. -/
theorem mixedMarkedRealization_weakEquivalence {X Y : SimplicialObject SSet.{u}} {f : X ⟶ Y}
    (hf : ∀ d, simplicialGeometricWeakEquivalences (f.app d)) :
    WeakEquivalence ((mixedMarkedRealization (stdSimplex ⋙ P)).map f) := by
  let T := R (P := P)
  have hi := mixedMarkedRealization_trivialCofibration adj hC hW hP
    (fun n ↦ anodyneExtensions_rowwiseMappingCylinderIn f hf (op ⦋n⦌))
  have hj := mixedMarkedRealization_trivialCofibration adj hC hW hP
    (fun n ↦ anodyneExtensions_rowwiseMappingCylinderTarget f (op ⦋n⦌))
  let : WeakEquivalence (T.map (rowwiseMappingCylinderIn f)) := (mem_trivialCofibrations_iff _).1 hi |>.2
  let : WeakEquivalence (T.map (rowwiseMappingCylinderTarget f)) := (mem_trivialCofibrations_iff _).1 hj |>.2
  let : WeakEquivalence (T.map (rowwiseMappingCylinderOut f)) :=
    weakEquivalence_of_precomp_of_fac (fg := 𝟙 _) (by
      rw [← T.map_comp, rowwiseMappingCylinderTarget_out, T.map_id])
  have h : T.map f = T.map (rowwiseMappingCylinderIn f) ≫ T.map (rowwiseMappingCylinderOut f) :=
    (T.map_comp _ _).symm.trans (congrArg T.map (rowwiseMappingCylinderIn_out f)) |>.symm
  rw [h]
  infer_instance

end

end HigherToposTheory.MarkedSSet
