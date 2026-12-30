module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralSymmetricUnit
public import HigherToposTheory.Chapter5.PointwiseUnitCriterion
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralSymmetricUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateFibers
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-!
# The direct pointwise route to the symmetric unit

HTT Proposition A.3.6.15 needs the contravariant exponential `a ↦ x^a` to
carry the opposite of a colimit cocone to a limit cone. The coherent route
constructs a global unit transformation for the opposite exponential, and
needs a coherent comparison of opposed paired families over the whole
parameter. The direct route needs no global unit and no left functor: by the
pointwise unit criterion it suffices to give, at every object `a`, one edge
`a ⟶ x^y` whose composition maps on mapping spaces are equivalences. The
strict twisted-arrow fiber test for such a single edge is the pointwise form
of the chosen-unit fiber test.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.AdjointFunctorCategories LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : SSet.{u}} [C.Quasicategory]

local notation "RMap" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "RMapMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

local instance : C.op.Quasicategory := quasicategory_op

section PointwiseUnit

variable {D : SSet.{u}} [D.Quasicategory] {R : D ⟶ C}

omit [D.Quasicategory] in
/-- The strict twisted-arrow comparison of a cylinder whose source moves
along an arbitrary edge `e : a ⟶ R y` is the composition map of `e`. No unit
transformation is involved. -/
theorem twistedArrowFiberPointwiseMate_eq_comparison
    {a : C _⦋0⦌} {y : D _⦋0⦌} (e : Edge a (R.app (op ⦋0⦌) y)) (b : D _⦋0⦌)
    (f : twistedArrowFiber y b ⟶ twistedArrowFiber a (R.app (op ⦋0⦌) b))
    (H : twistedArrowFiber y b ⊗ Δ[1] ⟶ twistedArrow C)
    (hS : H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (hT : H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm (R.app (op ⦋0⦌) b)))
    (h₀ : SSet.ι₀ ≫ H = f ≫ twistedArrowFiberInclusion _ _)
    (h₁ : SSet.ι₁ ≫ H = twistedArrowFiberInclusion _ _ ≫
      Functor.whiskerLeft twistedArrowOrdinal.op R) :
    toKanHomotopyCategory.map (oppositeStrictMappingFiberMap y b ≫ f) =
      toKanHomotopyCategory.map
        (pointwiseUnitComparison R e b ≫ oppositeStrictMappingFiberMap a (R.app (op ⦋0⦌) b)) := by
  unfold oppositeStrictMappingFiberMap
  let b₁ := R.app (op ⦋0⦌) b
  let p := twistedArrowProjection C
  let q := Limits.prod.lift (SSet.yonedaEquiv.symm e.edge) (SSet.const (opObjEquiv.symm b₁))
  let i := oppositeMappingFiberComparison y b
  let Rop : RMap (opObjEquiv.symm b : D.op _⦋0⦌) (opObjEquiv.symm y) ⟶
      RMap (opObjEquiv.symm b₁ : C.op _⦋0⦌) (opObjEquiv.symm (R.app (op ⦋0⦌) y)) :=
    RMapMap (opFunctor.map R) (opObjEquiv.symm b) (opObjEquiv.symm y)
  let F := (i ▷ Δ[1]) ≫ H
  let G := (Rop ▷ Δ[1]) ≫ oppositePostcompositionSourceCylinder e (opObjEquiv.symm b₁)
  have hk : (Limits.prod.lift (SSet.const a) (SSet.const (opObjEquiv.symm b₁)) :
      (Δ[0] : SSet.{u}) ⟶ C ⨯ C.op) = simplexFirstVertex q := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, Limits.prod.lift_fst, q]
      rw [← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · simp only [Category.assoc, Limits.prod.lift_snd, q, SSet.comp_const]
  have hF : F ≫ p = snd _ _ ≫ q := by
    apply Limits.prod.hom_ext
    · simp only [F, p, q, Category.assoc, twistedArrowProjection_fst, hS, Limits.prod.lift_fst]
      rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
    · simp only [F, p, q, Category.assoc, twistedArrowProjection_snd, hT, Limits.prod.lift_snd,
        SSet.comp_const]
      rfl
  have hG : G ≫ p = snd _ _ ≫ q := by
    apply Limits.prod.hom_ext
    · simp only [G, p, q, Category.assoc, twistedArrowProjection_fst,
        oppositePostcompositionSourceCylinder_source, Limits.prod.lift_fst,
        CartesianMonoidalCategory.whiskerRight_snd_assoc]
    · simp only [G, p, q, Category.assoc, twistedArrowProjection_snd,
        oppositePostcompositionSourceCylinder_target, Limits.prod.lift_snd, SSet.comp_const]
  have hF₀ : SSet.ι₀ ≫ F = (i ≫ f) ≫ twistedArrowFiberInclusion _ _ := by
    dsimp only [F]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, h₀, Category.assoc]
  have hG₀ : SSet.ι₀ ≫ G =
      (pointwiseUnitComparison R e b ≫ oppositeMappingFiberComparison a b₁) ≫
        twistedArrowFiberInclusion _ _ := by
    dsimp only [G]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc,
      oppositePostcompositionSourceCylinder_initial, Category.assoc,
      oppositeMappingFiberComparison_inclusion]
    rfl
  have hLast : SSet.ι₁ ≫ F = SSet.ι₁ ≫ G := by
    dsimp only [F, G]
    rw [← Category.assoc, ← Category.assoc, SSet.ι₁_comp, SSet.ι₁_comp,
      Category.assoc, Category.assoc, h₁, oppositePostcompositionSourceCylinder_terminal,
      oppositeMappingFiberComparison_inclusion_assoc]
    dsimp only [Rop]
    rw [← twistedReflection_naturality R]
    have h := (congrArg (fun m ↦ m ≫ (twistedArrowOppositeIso C).inv)
      (rightMappingComparison_naturality (opObjEquiv.symm b)
        (y := opObjEquiv.symm y) (opFunctor.map R))).symm
    simp only [Category.assoc] at h
    with_unfolding_all exact h
  exact geometricHomotopy_fiber_of_cylinders p (rightFibrations_twistedArrowProjection C)
    q hk F G hF hG hF₀ hG₀ hLast

/-- The whole strict-fiber map of such a cylinder is an equivalence exactly
when the edge is a unit at the given test object. -/
theorem twistedArrowFiberPointwiseMate_equivalence_iff
    {a : C _⦋0⦌} {y : D _⦋0⦌} (e : Edge a (R.app (op ⦋0⦌) y)) (b : D _⦋0⦌)
    (f : twistedArrowFiber y b ⟶ twistedArrowFiber a (R.app (op ⦋0⦌) b))
    (H : twistedArrowFiber y b ⊗ Δ[1] ⟶ twistedArrow C)
    (hS : H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (hT : H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm (R.app (op ⦋0⦌) b)))
    (h₀ : SSet.ι₀ ≫ H = f ≫ twistedArrowFiberInclusion _ _)
    (h₁ : SSet.ι₁ ≫ H = twistedArrowFiberInclusion _ _ ≫
      Functor.whiskerLeft twistedArrowOrdinal.op R) :
    HasSimplicialHomotopyInverse f ↔
      IsIso (toKanHomotopyCategory.map (pointwiseUnitComparison R e b)) := by
  let i := oppositeStrictMappingFiberMap y b
  let j := oppositeStrictMappingFiberMap a (R.app (op ⦋0⦌) b)
  have : IsIso (toKanHomotopyCategory.map i) :=
    oppositeMappingFiberComparison_isIso_geometric _ _
  have : IsIso (toKanHomotopyCategory.map j) :=
    oppositeMappingFiberComparison_isIso_geometric _ _
  have hEq := twistedArrowFiberPointwiseMate_eq_comparison e b f H hS hT h₀ h₁
  rw [Functor.map_comp, Functor.map_comp] at hEq
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (twistedArrowFiber y b).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection D) _
  let : (twistedArrowFiber a (R.app (op ⦋0⦌) b)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_twistedArrowProjection C) _
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan f, ← isIso_comp_left_iff (toKanHomotopyCategory.map i),
    hEq, isIso_comp_right_iff _ (toKanHomotopyCategory.map j)]

end PointwiseUnit

section DirectRoute

/-- A functor `R : C.op ⟶ C` with a pointwise unit at every object carries the
literal opposite of every colimit cocone to a limit cone. -/
theorem isLimitDiagram_oppositeCocone_of_forall_exists_isPointwiseUnit (R : C.op ⟶ C)
    (h : ∀ a : C _⦋0⦌, ∃ (y : C.op _⦋0⦌) (e : Edge a (R.app (op ⦋0⦌) y)), IsPointwiseUnit R e)
    {K : SSet.{u}} (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hq : IsColimitDiagram q) : IsLimitDiagram (oppositeCoconeDiagram q ≫ R) := by
  obtain ⟨l, hl⟩ := exists_leftAdjoint_of_forall_exists_isPointwiseUnit R h
  exact hl.isLimitDiagram_comp _ ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq)

/-- The strict twisted-arrow cylinders of single edges, one for each object
and with no global unit transformation, give the left adjoint of the
contravariant exponential. -/
theorem ProductAdjointFamily.exists_leftAdjoint_exponential_of_pointwiseCylinders
    {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul) (x : C _⦋0⦌)
    (h : ∀ a : C _⦋0⦌, ∃ (y : C.op _⦋0⦌) (e : Edge a ((F.exponential x).app (op ⦋0⦌) y)),
      ∀ b : C.op _⦋0⦌,
        ∃ (f : twistedArrowFiber y b ⟶
            twistedArrowFiber a ((F.exponential x).app (op ⦋0⦌) b))
          (H : twistedArrowFiber y b ⊗ Δ[1] ⟶ twistedArrow C),
          HasSimplicialHomotopyInverse f ∧
          H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge ∧
          H ≫ twistedArrowTarget C =
            SSet.const (opObjEquiv.symm ((F.exponential x).app (op ⦋0⦌) b)) ∧
          SSet.ι₀ ≫ H = f ≫ twistedArrowFiberInclusion _ _ ∧
          SSet.ι₁ ≫ H = twistedArrowFiberInclusion _ _ ≫
            Functor.whiskerLeft twistedArrowOrdinal.op (F.exponential x)) :
    ∃ l : C ⟶ C.op, IsQuasicategoryLeftAdjoint l (F.exponential x) := by
  apply exists_leftAdjoint_of_forall_exists_isPointwiseUnit
  intro a
  obtain ⟨y, e, he⟩ := h a
  refine ⟨y, e, fun b ↦ ?_⟩
  obtain ⟨f, H, hf, hS, hT, h₀, h₁⟩ := he b
  exact (twistedArrowFiberPointwiseMate_equivalence_iff e b f H hS hT h₀ h₁).1 hf

/-- **HTT Proposition A.3.6.15, direct unit route.** The contravariant
exponential `a ↦ x^a` sends the literal opposite of a colimit cocone to a
limit cone once each object has a single edge with strict twisted-arrow
cylinders of equivalences. -/
theorem ProductAdjointFamily.isLimitDiagram_oppositeCocone_of_pointwiseCylinders
    {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul) (x : C _⦋0⦌)
    (h : ∀ a : C _⦋0⦌, ∃ (y : C.op _⦋0⦌) (e : Edge a ((F.exponential x).app (op ⦋0⦌) y)),
      ∀ b : C.op _⦋0⦌,
        ∃ (f : twistedArrowFiber y b ⟶
            twistedArrowFiber a ((F.exponential x).app (op ⦋0⦌) b))
          (H : twistedArrowFiber y b ⊗ Δ[1] ⟶ twistedArrow C),
          HasSimplicialHomotopyInverse f ∧
          H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge ∧
          H ≫ twistedArrowTarget C =
            SSet.const (opObjEquiv.symm ((F.exponential x).app (op ⦋0⦌) b)) ∧
          SSet.ι₀ ≫ H = f ≫ twistedArrowFiberInclusion _ _ ∧
          SSet.ι₁ ≫ H = twistedArrowFiberInclusion _ _ ≫
            Functor.whiskerLeft twistedArrowOrdinal.op (F.exponential x))
    {K : SSet.{u}} (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hq : IsColimitDiagram q) : IsLimitDiagram (oppositeCoconeDiagram q ≫ F.exponential x) := by
  obtain ⟨l, hl⟩ := F.exists_leftAdjoint_exponential_of_pointwiseCylinders x h
  exact hl.isLimitDiagram_comp _ ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq)

end DirectRoute

end

end HigherToposTheory.WeakExponentialLimit
