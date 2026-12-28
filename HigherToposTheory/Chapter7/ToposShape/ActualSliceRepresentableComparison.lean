module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeFixedCoefficient
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter2.SliceEquivalences

/-!
# Representable right fibrations of actual fixed slice classifiers

At a fixed space the actual classifier's value is equivalent to the literal
slice of spaces. Transport of the represented target gives the established
universal-section comparison on the full actual space diagram.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

private theorem areHomotopic_lTopPoints_of_equivalence
    (x y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (f : (catInfinity.vertexEquiv x.val).1 ⟶ (catInfinity.vertexEquiv y.val).1)
    (hf : categoricalEquivalences f) :
    AreHomotopic (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ _) (SSet.const y) := by
  let C := catInfinity.vertexEquiv x.val
  let D := catInfinity.vertexEquiv y.val
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  have hC : IsInfinityTopos.{u, u + 1} C.1 := (mem_LTop_vertex_iff _).1 x.property
  have hD : IsInfinityTopos.{u, u + 1} D.1 := (mem_LTop_vertex_iff _).1 y.property
  let e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := catInfinityEdgeOf (C := C) (D := D) f
  let σ := SSet.yonedaEquiv e
  have hσ : σ ∈ LTop.{u}.obj (op ⦋1⦌) :=
    (mem_LTop_catInfinityEdgeOf_iff f).2 ⟨hC, hD, isLTopMorphism_of_categoricalEquivalence hf⟩
  let σL : (LTop.{u} : SSet.{u + 2}) _⦋1⦌ := ⟨σ, hσ⟩
  have hs : (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 2) σL = x := by
    apply Subtype.ext
    change (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e) = x.val
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply catInfinity.vertexEquiv.injective
    exact ((catInfinity.edgeEquiv C D).symm f).property.1
  have ht : (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 2) σL = y := by
    apply Subtype.ext
    change (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e) = y.val
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply catInfinity.vertexEquiv.injective
    exact ((catInfinity.edgeEquiv C D).symm f).property.2
  let z : Edge x y := ⟨σL, hs, ht⟩
  have hz : IsIso (HomotopyCategory.homMk z) :=
    isIso_homMk_of_edge_eq (Edge.mk' σL) z rfl
      (isIso_LTop_edge_of_categoricalEquivalence hC hD hf σL rfl)
  have h := (areHomotopic_const_of_isIso z hz).comp_left (stdSimplex.δ (0 : Fin 2))
  rw [SSet.comp_const, SSet.Edge.δ_zero_yonedaEquiv_symm] at h
  simpa only [SSet.yonedaEquiv_symm_zero] using h

set_option backward.isDefEq.respectTransparency false in
/-- The actual classifier at a fixed space represents its literal slice
topos in the opposite geometric-morphism chart. -/
theorem areHomotopic_actualSliceOppositeBase_point
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) (K : spaces.{u} _⦋0⦌) :
    AreHomotopic
      ((SSet.const (ULift.up K) : (Δ[0] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u}) ≫
        actualSliceOppositeBase ψ)
      (SSet.const (lTopOpVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K))) := by
  let x := ψ.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up K))
  let y := lTopVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K)
  obtain ⟨f, hf⟩ := exists_categoricalEquivalence_spacesSliceClassifierVertex ψ hψ K
  have hD : (catInfinity.vertexEquiv y.val).1 = spaceSliceTopos K :=
    congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv _)
  have h := areHomotopic_lTopPoints_of_equivalence x y (f ≫ eqToHom hD.symm)
    (categoricalEquivalences.comp_mem _ _ hf (categoricalEquivalences.of_isIso _))
  have hOp := h.op.comp_left (stdSimplex.opIso ⦋0⦌).inv
  rw [opFunctor_map_const_vertex, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id_assoc] at hOp
  let k : sliceClassifierSpaces.{u} _⦋0⦌ := ULift.up K
  change AreHomotopic (SSet.const k ≫ actualSliceOppositeBase ψ) _
  rw [SSet.const_comp]
  exact hOp

/-- Over the entire actual space diagram, arrows to its fixed classified slice
have the established universal-section comparison at that coefficient. -/
theorem rightFibrationZigzag_actualSliceClassifiedVertex_to_universalSections
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) (K : spaces.{u} _⦋0⦌) :
    let b := actualSliceOppositeBase ψ
    let x := b.app (op ⦋0⦌) (ULift.up K)
    RightFibrationZigzag
      ((Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection
        (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op))))
      ((Over.pullback b).obj (Over.mk (pullback.snd lTopOverInitialProj.{u} (lTopCartesianSpaceSection K)))) := by
  intro b x
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have h := areHomotopic_actualSliceOppositeBase_point hψ K
  let k : sliceClassifierSpaces.{u} _⦋0⦌ := ULift.up K
  change AreHomotopic (SSet.const k ≫ b)
    (SSet.const (lTopOpVertex (spaceSliceTopos K) (isInfinityTopos_spaceSliceTopos K))) at h
  rw [SSet.const_comp] at h
  exact ((rightFibrationZigzag_overcategory_of_homotopic_points h).trans
    (rightFibrationZigzag_lTopSlice_to_universalSections K)).baseChange b

/-- The literal map from arrows of spaces with target K to arrows in the
opposite classifier with the same classified target. -/
def actualSliceClassifierSliceMap
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    let b := actualSliceOppositeBase ψ
    let k : (Δ[0] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u} := SSet.const (ULift.up K)
    Over.mk (simplicialOvercategoryProjection k) ⟶
      (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (k ≫ b))) := by
  intro b k
  let u := simplicialOvercategoryPostcomp k b
  refine Over.homMk (pullback.lift u (simplicialOvercategoryProjection k) ?_) ?_
  · exact simplicialOvercategoryPostcomp_projection k b
  · exact pullback.lift_snd _ _ _

end
end HigherToposTheory.ToposShape
