module

import HigherToposTheory.Chapter4.FatUndercategory
import all HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter4.ConstantConeMappingSpace
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.FatJoinSimplices
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-! A comparison of fat composition witnesses that preserves both supplied short legs. -/

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev firstVertex : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)

/-- The two prescribed short legs of a fat composition witness. In this
orientation the last leg is the given cone, so its parameter is fixed. -/
abbrev fatLimitCompositionInclusion (T : SSet.{u}) :=
  fatJoinPushoutMap (initial.to T) firstVertex

/-- Restriction to the two specified short legs of a fat witness is a
trivial Kan fibration on the whole space of witnesses. -/
theorem rlp_fatLimitCompositionRestriction (T Q : SSet.{u}) [Q.Quasicategory] :
    (monomorphisms SSet.{u}).rlp ((pre (fatLimitCompositionInclusion T)).app Q) := by
  have h := leftAnodyneExtensions_initialVertex.{u} 1
  let : Mono firstVertex := ⟨fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact (categoricalAnodyneExtensions_fatJoinPushoutMap (initial.to T) firstVertex h).rlp_pre

/-- Two witnesses with the same short legs admit a coherent comparison
relative to those legs. Their full simplicial parameter is retained. -/
theorem exists_fatLimitCompositionWitnessComparison (T Q : SSet.{u}) [Q.Quasicategory]
    {U : SSet.{u}} (f g : U ⟶ (ihom (fatJoin T Δ[1])).obj Q)
    (w : f ≫ (pre (fatLimitCompositionInclusion T)).app Q =
      g ≫ (pre (fatLimitCompositionInclusion T)).app Q) :
    ∃ H : U ⊗ coherentIso.{u} ⟶ (ihom (fatJoin T Δ[1])).obj Q,
      lift (𝟙 U) (SSet.const coherentIso.x₀) ≫ H = f ∧
      lift (𝟙 U) (SSet.const coherentIso.x₁) ≫ H = g ∧
      H ≫ (pre (fatLimitCompositionInclusion T)).app Q =
        fst U coherentIso ≫ f ≫ (pre (fatLimitCompositionInclusion T)).app Q := by
  obtain ⟨H, h₀, h₁, h⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (rlp_fatLimitCompositionRestriction T Q) rfl w.symm
  exact ⟨H, h₀, h₁, by simpa only [Category.assoc] using h⟩


private abbrev triangleVertexProduct (T : SSet.{u}) (i : Fin 3) :
    T ⟶ T ⊗ (Δ[2] : SSet.{u}) :=
  lift (𝟙 T) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))

private abbrev triangleFatJoinOrdinal (T : SSet.{u}) :
    (T ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  ((lift (SSet.stdSimplex.isTerminalObj₀.from (T ⊗ (Δ[1] : SSet.{u}))) (snd T Δ[1])) ▷ Δ[1]) ≫
    fatJoinStdCylinderOrdinal 0 1

private abbrev triangleFatJoinPrism (T : SSet.{u}) :
    (T ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ T ⊗ (Δ[2] : SSet.{u}) :=
  lift (fst _ _ ≫ fst _ _) (triangleFatJoinOrdinal T)

private theorem triangleFatJoinPrism_zero (T : SSet.{u}) :
    SSet.ι₀ ≫ triangleFatJoinPrism T = fst _ _ ≫ triangleVertexProduct T 0 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
    apply SSet.hom_ext
    intro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    apply Fin.ext
    simp only [triangleFatJoinOrdinal, NatTrans.comp_app, ConcreteCategory.comp_apply,
      fatJoinStdCylinderOrdinal_apply]
    rfl

private theorem triangleFatJoinPrism_one (T : SSet.{u}) :
    SSet.ι₁ ≫ triangleFatJoinPrism T = T ◁ SSet.stdSimplex.δ (0 : Fin 3) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerLeft_fst]
    rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp]
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerLeft_snd]
    apply SSet.hom_ext
    intro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    apply Fin.ext
    simp only [triangleFatJoinOrdinal, NatTrans.comp_app, ConcreteCategory.comp_apply,
      fatJoinStdCylinderOrdinal_apply]
    change 1 + (z.2 i : ℕ) = ((0 : Fin 3).succAbove (z.2 i) : ℕ)
    generalize z.2 i = v
    fin_cases v <;> decide

/-- Turn a prism with fixed first vertex and fixed last face into a fat
composition witness, with the original parameter in the free join factor. -/
def fatLimitWitnessOfPrism {T Q : SSet.{u}}
    (P : T ⊗ (Δ[2] : SSet.{u}) ⟶ Q) (x : Q _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ Q)
    (hx : triangleVertexProduct T 0 ≫ P = SSet.const x)
    (he : (T ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ P = snd T Δ[1] ≫ e) :
    fatJoin T (Δ[1] : SSet.{u}) ⟶ Q :=
  fatJoin.desc (SSet.const x) (triangleFatJoinPrism T ≫ P) e
    (by rw [← Category.assoc, triangleFatJoinPrism_zero, Category.assoc, hx])
    (by rw [← Category.assoc, triangleFatJoinPrism_one, he])

/-- Reading a short or long face of the witness fixes the corresponding
vertex of the last leg, while retaining the full probe parameter. -/
theorem fatLimitWitnessOfPrism_cylinder {T Q : SSet.{u}}
    (P : T ⊗ (Δ[2] : SSet.{u}) ⟶ Q) (x : Q _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ Q)
    (hx : triangleVertexProduct T 0 ≫ P = SSet.const x)
    (he : (T ◁ SSet.stdSimplex.δ (0 : Fin 3)) ≫ P = snd T Δ[1] ≫ e)
    (i : Fin 2) :
    ((lift (𝟙 T) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) ▷ (Δ[1] : SSet.{u})) ≫
      fatJoinCylinder T Δ[1] ≫ fatLimitWitnessOfPrism P x e hx he =
        (T ◁ SSet.stdSimplex.δ (if i = 0 then (2 : Fin 3) else 1)) ≫ P := by
  rw [fatLimitWitnessOfPrism, fatJoin.cylinder_desc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [triangleFatJoinPrism]
  · simp only [triangleFatJoinPrism, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerLeft_snd]
    apply SSet.hom_ext
    intro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro j
    apply Fin.ext
    simp only [triangleFatJoinOrdinal, NatTrans.comp_app, ConcreteCategory.comp_apply,
      fatJoinStdCylinderOrdinal_apply]
    change (if z.2 j = 0 then 0 else 0 + 1 + (i : ℕ)) =
      ((if i = 0 then (2 : Fin 3) else 1).succAbove (z.2 j) : ℕ)
    generalize z.2 j = v
    fin_cases i <;> fin_cases v <;> decide


/-- Reverse the witness supplied by the constant-cone mapping-space
criterion on the opposite of a limit diagram. The reversed ends are the
specified cone edge and the same fixed probe endpoint. -/
theorem exists_oppositeLimitFatCompositionWitness {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ C) {x : C.op _⦋0⦌}
    (hx : colimitConeDiagram (oppositeLimitConeDiagram q) = SSet.const x)
    (z : C.op _⦋0⦌) {T : SSet.{u}}
    (f : T ⟶ LeanFormalizations.Quasicategories.leftMappingSpace
      (colimitConeApex (oppositeLimitConeDiagram q)) z) :
    let q' := oppositeLimitConeDiagram q
    let Q := (ihom K.op).obj C.op
    letI : C.op.Quasicategory := quasicategory_op
    ∃ w : fatJoin (Δ[1] : SSet.{u}) T ⟶ Q,
      fatEdgeCylinder 1 T ≫ w =
        curry (snd K.op ((Δ[1] : SSet.{u}) ⊗ T) ≫ colimitConeApexMappingCylinder q' z f) ∧
      (cylinderMappingFiberHomEquiv x z
        (uncurry (f ≫ constantConeMappingSpaceComposition q' hx z))).val =
          (constantDiagramCylinderReorder K.op T).hom ≫ uncurry (fatEdgeCylinder 0 T ≫ w) ∧
      fatJoinInr T.op (Δ[1] : SSet.{u}).op ≫ (fatJoinOpIso Δ[1] T).inv ≫
          SSet.opFunctor.map w =
        SSet.opFunctor.map (colimitConeNaturalTransformation q') ∧
      fatJoinInl T.op (Δ[1] : SSet.{u}).op ≫ (fatJoinOpIso Δ[1] T).inv ≫
          SSet.opFunctor.map w =
        SSet.opFunctor.map (SSet.const (SSet.functionSpaceVertexEquiv K.op C.op (SSet.const z))) := by
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨w, h₀, h₁, hs, hl⟩ :=
    exists_constantConeMappingSpaceCompositionWitness (oppositeLimitConeDiagram q) hx z f
  refine ⟨w, hs, hl, ?_, ?_⟩
  · rw [fatJoinOpIso_inv_inr_assoc, ← SSet.opFunctor.map_comp, h₀]
  · rw [fatJoinOpIso_inv_inl_assoc, ← SSet.opFunctor.map_comp, h₁]
    rfl

end

end HigherToposTheory
