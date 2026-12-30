module

public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.TruncatedObjects

import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-! Literal units for inclusions between successive levels of truncated objects. -/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace TruncationReflection

noncomputable section

/-- A final object suffices for the original degree `-2` reflection. -/
theorem exists_negTwo_unit {C : SSet.{u}} [C.Quasicategory]
    (h : ∃ x : C _⦋0⦌, SimplicialMap.IsHFinal x) :
    ∃ L : C ⟶ (truncatedObjects (-2) C : SSet.{u}), ∃ η : AdjunctionUnitTransformation L ((truncatedObjects (-2) C).ι), η.IsUnit := by
  let : ((truncatedObjects (-2) C : SSet.{u})).Quasicategory := fullSubcategory_quasicategory _
  have hp : truncatedObjectProperty (-2) C = hFinal C := by
    ext x
    induction x using SSet.HomotopyCategory.rec with
    | mk x => exact isTruncatedObject_neg_two_iff_isHFinal x
  have hR : IsReflectiveSubcategory (truncatedObjectProperty (-2) C) :=
    hp ▸ isReflectiveSubcategory_hFinal_of_exists_isHFinal h
  obtain ⟨L, hL⟩ := hR
  exact ⟨L, (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL⟩

/-- The inclusion of a lower truncation level into a higher one. -/
def nestedInclusion {C : SSet.{u}} [C.Quasicategory] {m n : ℤ} (hmn : m ≤ n) :
    (truncatedObjects m C : SSet.{u}) ⟶ (truncatedObjects n C : SSet.{u}) :=
  Subcomplex.homOfLE (S₁ := truncatedObjects m C) (S₂ := truncatedObjects n C) (by
    intro d x hx
    apply (mem_fullSubcategory_obj (truncatedObjectProperty n C) x).2
    intro a
    exact IsTruncatedObject.mono hmn ((mem_fullSubcategory_obj (truncatedObjectProperty m C) x).1 hx a))

@[reassoc (attr := simp)]
theorem nestedInclusion_inc {C : SSet.{u}} [C.Quasicategory] {m n : ℤ} (hmn : m ≤ n) :
    nestedInclusion (C := C) hmn ≫ (truncatedObjects n C).ι = (truncatedObjects m C).ι :=
  by unfold nestedInclusion; exact Subcomplex.homOfLE_ι _

private theorem isFullyFaithful_opposite {A B : SSet.{u}} (i : A ⟶ B)
    (hi : SimplicialMap.IsFullyFaithful i) : SimplicialMap.IsFullyFaithful (opFunctor.map i) := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hi ⊢
  intro y x
  obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective y
  obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
  let e := geometricHomOppositeIso (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y)
  let f := homotopyHomMap (opFunctor.map i) (x := opObjEquiv.symm y) (y := opObjEquiv.symm x) rfl rfl
  have he : f ≫ e.hom = (geometricHomOppositeIso x y).hom ≫
      homotopyHomMap i (x := x) (y := y) rfl rfl :=
    geometricHomOppositeIso_naturality i x y
  have : IsIso (homotopyHomMap i (x := x) (y := y) rfl rfl) := hi x y
  have hc : IsIso ((geometricHomOppositeIso x y).hom ≫
      homotopyHomMap i (x := x) (y := y) rfl rfl) := inferInstance
  exact (@isIso_comp_right_iff _ _ _ _ _ f e.hom e.isIso_hom).1 (he.symm ▸ hc)

private theorem isIso_oppositeMappingSpaceMap {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {i : A ⟶ B} (hi : SimplicialMap.IsFullyFaithful i)
    (x y : A.op _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map i) x y)) := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      ((opFunctor.map i).app (op ⦋0⦌) x) ((opFunctor.map i).app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
      (isFullyFaithful_opposite i hi) x y)

private theorem intervalFace_whiskerRight {A B : SSet.{u}} (i : A ⟶ B) (a : Fin 2) :
    IntervalCorrespondence.intervalFace A a ≫ (i ▷ (Δ[1] : SSet.{u})) =
      i ≫ IntervalCorrespondence.intervalFace B a := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [IntervalCorrespondence.intervalFace, SSet.comp_const]

/-- The restricted cylinder lands simplexwise in the higher truncation level. -/
def restrictUnit {C : SSet.{u}} [C.Quasicategory] {m n : ℤ} (hmn : m ≤ n)
    {L : C ⟶ (truncatedObjects m C : SSet.{u})} (η : AdjunctionUnitTransformation L ((truncatedObjects m C).ι)) :
    AdjunctionUnitTransformation ((truncatedObjects n C).ι ≫ L) (nestedInclusion hmn) := by
  let j := (truncatedObjects n C).ι
  let H := (j ▷ (Δ[1] : SSet.{u})) ≫ η.h
  have h₀ : IntervalCorrespondence.intervalFace ((truncatedObjects n C : SSet.{u})) 0 ≫ H = j := by
    rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
    change j ≫ (SSet.ι₀ ≫ η.h) = j
    rw [η.h₀, Category.comp_id]
  have h₁ : IntervalCorrespondence.intervalFace ((truncatedObjects n C : SSet.{u})) 1 ≫ H =
      (j ≫ L ≫ nestedInclusion hmn) ≫ j := by
    rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
    change j ≫ (SSet.ι₁ ≫ η.h) = _
    rw [η.h₁, Category.assoc, Category.assoc, nestedInclusion_inc]
  have hH : Subcomplex.range H ≤ truncatedObjects n C := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨x, a⟩
    have ha : a = stdSimplex.obj₀Equiv.symm 0 ∨ a = stdSimplex.obj₀Equiv.symm 1 := by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
      fin_cases i <;> simp
    rcases ha with rfl | rfl
    · have he := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) x
      exact (mem_fullSubcategory_obj_zero _ _).1 (he.symm ▸ x.property)
    · have he := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) x
      exact (mem_fullSubcategory_obj_zero _ _).1
        (he.symm ▸ ((j ≫ L ≫ nestedInclusion hmn).app (op ⦋0⦌) x).property)
  apply simplicialHomotopyOfCylinder (Subcomplex.lift H hH)
  · apply (cancel_mono j).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    exact h₀
  · apply (cancel_mono j).1
    rw [Category.assoc _ (Subcomplex.lift H hH), Subcomplex.lift_ι]
    change IntervalCorrespondence.intervalFace (truncatedObjects n C : SSet.{u}) 1 ≫ H = _
    simpa only [Category.assoc] using h₁

/-- The very same unit cylinder is recovered after inclusion into the original category. -/
@[reassoc]
theorem restrictUnit_h_inc {C : SSet.{u}} [C.Quasicategory] {m n : ℤ} (hmn : m ≤ n)
    {L : C ⟶ (truncatedObjects m C : SSet.{u})} (η : AdjunctionUnitTransformation L ((truncatedObjects m C).ι)) :
    (restrictUnit hmn η).h ≫ (truncatedObjects n C).ι = ((truncatedObjects n C).ι ▷ (Δ[1] : SSet.{u})) ≫ η.h := by
  unfold restrictUnit
  dsimp only [simplicialHomotopyOfCylinder]
  rw [Subcomplex.lift_ι]

/-- The restriction uses the original whole cylinder even after a moving diagram
is substituted for the source. -/
theorem restrictUnit_along_diagram {A C : SSet.{u}} [C.Quasicategory] {m n : ℤ} (hmn : m ≤ n)
    {L : C ⟶ (truncatedObjects m C : SSet.{u})}
    (η : AdjunctionUnitTransformation L (truncatedObjects m C).ι)
    (d : A ⟶ (truncatedObjects n C : SSet.{u})) :
    (d ▷ (Δ[1] : SSet.{u})) ≫ (restrictUnit hmn η).h ≫ (truncatedObjects n C).ι =
      ((d ≫ (truncatedObjects n C).ι) ▷ (Δ[1] : SSet.{u})) ≫ η.h := by
  rw [restrictUnit_h_inc, ← Category.assoc, comp_whiskerRight]

private theorem restrictUnit_component {C : SSet.{u}} [C.Quasicategory] {m n : ℤ} {hmn : m ≤ n}
    {L : C ⟶ (truncatedObjects m C : SSet.{u})}
    (η : AdjunctionUnitTransformation L (truncatedObjects m C).ι)
    (x : (truncatedObjects n C : SSet.{u}) _⦋0⦌) :
    ((restrictUnit hmn η).component x).map (truncatedObjects n C).ι =
      (η.component ((truncatedObjects n C).ι.app (op ⦋0⦌) x)).ofEq rfl
        (by
          have h : (truncatedObjects n C).ι ≫ (L ≫ (truncatedObjects m C).ι) =
              ((truncatedObjects n C).ι ≫ L ≫ nestedInclusion hmn) ≫
                (truncatedObjects n C).ι := by simp only [Category.assoc, nestedInclusion_inc]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x) := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm ((restrictUnit hmn η).component x).edge ≫ _ =
    SSet.yonedaEquiv.symm (η.component _).edge
  rw [AdjunctionUnitTransformation.component_yoneda, Category.assoc, restrictUnit_h_inc,
    AdjunctionUnitTransformation.component_yoneda]
  exact vertexEvaluation_whiskerRight x _ _

private theorem isIso_map_postcompose_congr {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} {y x : A _⦋0⦌} {z : B _⦋0⦌}
    {e : Edge (f.app (op ⦋0⦌) x) z} {e' : Edge (g.app (op ⦋0⦌) x) z}
    (h : f = g) (he : e.edge = e'.edge) :
    IsIso (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap f y x) ≫
      toKanHomotopyCategory.map (rightMappingSpacePostcompose (f.app (op ⦋0⦌) y) e)) ↔
    IsIso (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap g y x) ≫
      toKanHomotopyCategory.map (rightMappingSpacePostcompose (g.app (op ⦋0⦌) y) e')) := by
  subst g
  rw [Edge.ext he]

set_option backward.isDefEq.respectTransparency false in
/-- The restricted unit has the original mapping-space universal property inside the higher
truncated subcategory. -/
theorem restrictUnit_isUnit {C : SSet.{u}} [C.Quasicategory] {m n : ℤ} (hmn : m ≤ n)
    {L : C ⟶ (truncatedObjects m C : SSet.{u})}
    (η : AdjunctionUnitTransformation L (truncatedObjects m C).ι) (hη : η.IsUnit) :
    letI : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (restrictUnit hmn η).IsUnit := by
  let A := (truncatedObjects n C : SSet.{u})
  let B := (truncatedObjects m C : SSet.{u})
  let j := (truncatedObjects n C).ι
  let i := nestedInclusion (C := C) hmn
  let : A.Quasicategory := fullSubcategory_quasicategory _
  let : B.Quasicategory := fullSubcategory_quasicategory _
  let : A.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  intro x y
  let ξ := restrictUnit hmn η
  let e := ξ.component x
  let x' := opObjEquiv.symm x
  let y' := opObjEquiv.symm y
  let lx := opObjEquiv.symm ((j ≫ L).app (op ⦋0⦌) x)
  let jop := opFunctor.map j
  let iop := opFunctor.map i
  let w := iop.app (op ⦋0⦌) y'
  let d := iop.app (op ⦋0⦌) lx
  have hj := isIso_oppositeMappingSpaceMap (isFullyFaithful_fullSubcategory_ι
    (truncatedObjectProperty n C)) w x'
  let rm := @LeanFormalizations.Quasicategories.rightMappingSpaceMap
  let K := toKanHomotopyCategory.{u}
  have hcmp :
      K.map (rm jop w d) ≫
        K.map (rightMappingSpacePostcompose (jop.app (op ⦋0⦌) w) ((opEdge e).map jop)) =
      K.map (rightMappingSpacePostcompose w (opEdge e)) ≫ K.map (rm jop w x') :=
    rightMappingSpacePostcompose_naturality_in_homotopyCategory jop w (opEdge e)
  change IsIso (K.map (rm iop y' lx ≫ rightMappingSpacePostcompose w (opEdge e)))
  apply (isIso_comp_right_iff _ (K.map (rm jop w x'))).1
  rw [Functor.map_comp, Category.assoc, ← hcmp, ← Category.assoc, ← Functor.map_comp,
    ← rightMappingSpaceMap_comp]
  have he := restrictUnit_component (hmn := hmn) η x
  have hcomp : iop ≫ jop = opFunctor.map (truncatedObjects m C).ι := by
    rw [← opFunctor.map_comp]
    exact congrArg opFunctor.map (nestedInclusion_inc hmn)
  have hEdge : ((opEdge e).map jop).edge = (opEdge (η.component (j.app (op ⦋0⦌) x))).edge := by
    change opObjEquiv.symm (e.map j).edge = _
    exact congrArg opObjEquiv.symm (congrArg Edge.edge he)
  apply (isIso_map_postcompose_congr hcomp hEdge).2
  rw [← Functor.map_comp]
  exact hη (j.app (op ⦋0⦌) x) y

/-- The literal inclusion in the finite truncation tower has the adjoint obtained by
restricting ambient truncation, with its original restricted unit. -/
theorem isLeftAdjoint_nested {C : SSet.{u}} [C.Quasicategory] {m n : ℤ} (hmn : m ≤ n)
    {L : C ⟶ (truncatedObjects m C : SSet.{u})}
    (η : AdjunctionUnitTransformation L (truncatedObjects m C).ι) (hη : η.IsUnit) :
    IsQuasicategoryLeftAdjoint ((truncatedObjects n C).ι ≫ L) (nestedInclusion hmn) := by
  let : (truncatedObjects m C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects n C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨restrictUnit hmn η, restrictUnit_isUnit hmn η hη⟩

end

end TruncationReflection
end HigherToposTheory
