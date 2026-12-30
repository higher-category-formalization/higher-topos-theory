module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
public import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedMirror
import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.TwistedArrowHorn
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredLifting
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import all HigherToposTheory.Chapter5.FilteredRestriction
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ExponentialFamily

/-!
# The coherent mate on the twisted parameter

The chosen paired family gives a unit on the complete twisted parameter.
A cylinder into the fixed target can be evaluated in the right adjoint
along the opposite endpoint of that parameter.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

section Paired

variable {B C : SSet.{u}} [C.Quasicategory]
variable {mul : C ⊗ C ⟶ C} (P : ProductAdjointFamily mul) (Z Y : B ⟶ C)
variable (x : C _⦋0⦌)

private abbrev interval : SSet.{u} := Δ[1]

/-- The specified product evaluated on the positive endpoint and read in
the right adjoint at the opposite endpoint of the twisted parameter. -/
def ProductAdjointFamily.twistedEvaluationSourceAlong {Q : SSet.{u}}
    (z : Q ⟶ C) (d : Q ⟶ T B) : Q ⟶ C :=
  lift (lift z (d ≫ tgt B ≫ Y) ≫ mul) (d ≫ src B ≫ opFunctor.map Y) ≫
    rightFamily (P.paired ≫ rightEndpoint C C)

/-- The original paired unit pulled back along the two actual endpoint maps. -/
def ProductAdjointFamily.twistedEvaluationUnitAlong {Q : SSet.{u}}
    (z : Q ⟶ C) (d : Q ⟶ T B) :
    SSet.Homotopy z (P.twistedEvaluationSourceAlong Y z d) := by
  let q := familyOfPairedMap (Y ≫ P.paired)
  let j : Q ⟶ C ⊗ T B := lift z d
  refine ⟨(j ▷ interval) ≫ q.unitFamily.h, ?_, ?_, ?_⟩
  · change IntervalCorrespondence.intervalFace Q 0 ≫ (j ▷ interval) ≫ q.unitFamily.h =
      z
    rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
    have h : IntervalCorrespondence.intervalFace (C ⊗ T B) 0 ≫ q.unitFamily.h = fst C (T B) :=
      q.unitFamily.h₀
    rw [h]
    exact lift_fst _ _
  · change IntervalCorrespondence.intervalFace Q 1 ≫ (j ▷ interval) ≫ q.unitFamily.h =
      P.twistedEvaluationSourceAlong Y z d
    rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
    have h : IntervalCorrespondence.intervalFace (C ⊗ T B) 1 ≫ q.unitFamily.h =
        composite q.left q.right := q.unitFamily.h₁
    rw [h]
    let r := P.paired ≫ rightEndpoint C C
    have hL : leftFamily q.left = (C ◁ Y) ≫ mul := by
      change leftFamily ((Y ≫ P.paired) ≫ leftEndpoint C C) = _
      rw [Category.assoc, leftFamily_naturality, P.originalProduct]
    have hR : rightFamily q.right = (C ◁ opFunctor.map Y) ≫ rightFamily r := by
      change rightFamily ((Y ≫ P.paired) ≫ rightEndpoint C C) = _
      rw [Category.assoc, rightFamily_naturality]
    rw [composite, ← Category.assoc j, comp_lift, hL, hR, ← Category.assoc _ (C ◁ opFunctor.map Y),
      lift_whiskerLeft]
    change lift ((j ≫ (C ◁ tgt B)) ≫ (C ◁ Y) ≫ mul)
      (((j ≫ snd C (T B)) ≫ src B) ≫ opFunctor.map Y) ≫ rightFamily r = _
    have hJ₁ : j ≫ (C ◁ tgt B) ≫ (C ◁ Y) = lift z (d ≫ tgt B ≫ Y) := by
      dsimp only [j]
      rw [← whiskerLeft_comp, lift_whiskerLeft]
    have hs : j ≫ snd C (T B) = d := lift_snd _ _
    rw [hs, ← Category.assoc (j ≫ (C ◁ tgt B)), Category.assoc j, hJ₁]
    rfl
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨_, h⟩, _⟩
    exact False.elim h

/-- On a diagonal parameter the cylinder is the actual chosen pointwise
unit, restricted only by the first-factor diagram. -/
theorem ProductAdjointFamily.twistedEvaluationUnitAlong_atPoint {Q : SSet.{u}}
    (z : Q ⟶ C) (a : (Δ[0] : SSet.{u}) ⟶ B) :
    (P.twistedEvaluationUnitAlong Y z
      (stdSimplex.isTerminalObj₀.from Q ≫ twistedPoint ≫ Tmap a)).h =
        (z ▷ Δ[1]) ≫ ((familyOfPairedMap P.paired).unit (a ≫ Y)).h := by
  let q := familyOfPairedMap (Y ≫ P.paired)
  have h : lift z (stdSimplex.isTerminalObj₀.from Q ≫ twistedPoint ≫ Tmap a) =
      z ≫ atPoint C (twistedPoint ≫ Tmap a) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, Category.assoc, atPoint_fst, Category.comp_id]
    · rw [atPoint, Category.assoc, lift_snd, lift_snd, ← Category.assoc]
      have hz : z ≫ stdSimplex.isTerminalObj₀.from C = stdSimplex.isTerminalObj₀.from Q :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [reassoc_of% hz, Category.assoc]
  have hu : (q.unit a).h = ((familyOfPairedMap P.paired).unit (a ≫ Y)).h := by
    rw [← Families.unit_restrict_h, familyOfPairedMap_restrict]
  change (lift z (stdSimplex.isTerminalObj₀.from Q ≫ twistedPoint ≫ Tmap a) ▷ Δ[1]) ≫
    q.unitFamily.h = _
  rw [h, MonoidalCategory.comp_whiskerRight_assoc, ← hu]
  rfl

/-- The specified product evaluated on the positive endpoint and read in
the right adjoint at the opposite endpoint of the twisted parameter. -/
def ProductAdjointFamily.twistedEvaluationSource : T B ⟶ C :=
  lift (tgt B ≫ lift Z Y ≫ mul) (src B ≫ opFunctor.map Y) ≫
    rightFamily (P.paired ≫ rightEndpoint C C)

/-- The original paired unit pulled back along the two actual endpoint maps. -/
def ProductAdjointFamily.twistedEvaluationUnit :
    SSet.Homotopy (tgt B ≫ Z) (P.twistedEvaluationSource Z Y) := by
  have h : P.twistedEvaluationSourceAlong Y (tgt B ≫ Z) (𝟙 (T B)) =
      P.twistedEvaluationSource Z Y := by
    simp only [ProductAdjointFamily.twistedEvaluationSourceAlong,
      ProductAdjointFamily.twistedEvaluationSource, Category.id_comp, ← comp_lift, Category.assoc]
  rw [← h]
  exact P.twistedEvaluationUnitAlong Y (tgt B ≫ Z) (𝟙 (T B))

/-- Evaluate a cylinder into the fixed target by the actual right family.
This uses the opposite endpoint in every degree. -/
def ProductAdjointFamily.twistedRightEvaluation
    (evaluation : SSet.Homotopy (lift Z Y ≫ mul) (SSet.const x)) :
    SSet.Homotopy (P.twistedEvaluationSource Z Y)
      (src B ≫ opFunctor.map Y ≫ P.exponential x) := by
  let r := rightFamily (P.paired ≫ rightEndpoint C C)
  let j := src B ≫ opFunctor.map Y
  let D := T B
  refine ⟨lift ((tgt B ▷ interval) ≫ evaluation.h) (fst D interval ≫ j) ≫ r, ?_, ?_, ?_⟩
  · change IntervalCorrespondence.intervalFace D 0 ≫ lift _ _ ≫ r =
      P.twistedEvaluationSource Z Y
    have h : IntervalCorrespondence.intervalFace B 0 ≫ evaluation.h = lift Z Y ≫ mul :=
      evaluation.h₀
    rw [← Category.assoc, comp_lift,
      ← Category.assoc (IntervalCorrespondence.intervalFace D 0) (tgt B ▷ interval),
      intervalFace_whiskerRight, Category.assoc, h]
    simp [IntervalCorrespondence.intervalFace, ProductAdjointFamily.twistedEvaluationSource,
      D, j, r]
  · change IntervalCorrespondence.intervalFace D 1 ≫ lift _ _ ≫ r =
      src B ≫ opFunctor.map Y ≫ P.exponential x
    have h : IntervalCorrespondence.intervalFace B 1 ≫ evaluation.h = SSet.const x :=
      evaluation.h₁
    rw [← Category.assoc, comp_lift,
      ← Category.assoc (IntervalCorrespondence.intervalFace D 1) (tgt B ▷ interval),
      intervalFace_whiskerRight, Category.assoc, h]
    unfold ProductAdjointFamily.exponential
    change _ = j ≫ (lift (SSet.const x) (𝟙 C.op) ≫ r)
    simp [IntervalCorrespondence.intervalFace, ← Category.assoc j, comp_lift]
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨_, h⟩, _⟩
    exact False.elim h

end Paired

section Transport

variable {U V W C : SSet.{u}}

private abbrev twistedMap (f : V ⟶ W) : twistedArrow V ⟶ twistedArrow W :=
  Functor.whiskerLeft twistedArrowOrdinal.op f

private def twistedPair (V W : SSet.{u}) :
    twistedArrow V ⊗ twistedArrow W ⟶ twistedArrow (V ⊗ W) where
  app _ := ↾fun a ↦ (a.1, a.2)
  naturality _ _ _ := rfl

private theorem twistedMap_source (f : V ⟶ W) :
    twistedMap f ≫ twistedArrowSource W = twistedArrowSource V ≫ f := by
  ext1 _d
  exact (f.naturality _).symm

private theorem twistedMap_target (f : V ⟶ W) :
    twistedMap f ≫ twistedArrowTarget W = twistedArrowTarget V ≫ opFunctor.map f := by
  ext1 d
  obtain ⟨d⟩ := d
  apply ConcreteCategory.hom_ext
  intro a
  apply opObjEquiv.injective
  change opObjEquiv ((twistedArrowTarget W).app (op d) (f.app _ a)) =
    opObjEquiv ((opFunctor.map f).app (op d) ((twistedArrowTarget V).app (op d) a))
  rw [twistedArrowTarget_app, opFunctor_map, Equiv.apply_symm_apply, twistedArrowTarget_app]
  exact (f.naturality_apply _ a).symm

@[reassoc] private theorem twistedPair_source (g : U ⟶ twistedArrow V) (h : U ⟶ twistedArrow W) :
    lift g h ≫ twistedPair V W ≫ twistedArrowSource (V ⊗ W) =
      lift (g ≫ twistedArrowSource V) (h ≫ twistedArrowSource W) := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro a
  rfl

private theorem twistedPair_target (g : U ⟶ twistedArrow V) (h : U ⟶ twistedArrow W) :
    lift g h ≫ twistedPair V W ≫ twistedArrowTarget (V ⊗ W) ≫
      CartesianMonoidalCategory.prodComparison opFunctor V W =
      lift (g ≫ twistedArrowTarget V) (h ≫ twistedArrowTarget W) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.prodComparison_fst, lift_fst]
    apply SSet.hom_ext
    rintro ⟨_d⟩
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  · rw [Category.assoc, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.prodComparison_snd, lift_snd]
    apply SSet.hom_ext
    rintro ⟨_d⟩
    apply ConcreteCategory.hom_ext
    intro a
    rfl

private theorem op_const_map (y : V _⦋0⦌) :
    opFunctor.map (SSet.const y : U ⟶ V) = SSet.const (opObjEquiv.symm y) := by
  apply SSet.hom_ext
  rintro ⟨⟨_n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  rfl

/-- A lift of a source homotopy in the actual twisted-arrow right fibration,
keeping the opposite target strictly fixed and prescribing the final arrow. -/
structure TwistedSourceLift {S₀ S₁ : U ⟶ C} (η : SSet.Homotopy S₀ S₁)
    (D : U ⟶ C.op) (a : U ⟶ twistedArrow C) where
  cylinder : U ⊗ Δ[1] ⟶ twistedArrow C
  terminal : IntervalCorrespondence.intervalFace U 1 ≫ cylinder = a
  source : cylinder ≫ twistedArrowSource C = η.h
  target : cylinder ≫ twistedArrowTarget C = fst U Δ[1] ≫ D

/-- Transport along the first endpoint uses one lift of a full cylinder. -/
def TwistedSourceLift.ofRightFibration [C.Quasicategory] {S₀ S₁ : U ⟶ C} (η : SSet.Homotopy S₀ S₁)
    (D : U ⟶ C.op) (a : U ⟶ twistedArrow C)
    (ha : a ≫ twistedArrowSource C = S₁) (hd : a ≫ twistedArrowTarget C = D) :
    TwistedSourceLift η D a := by
  let b : U ⊗ Δ[1] ⟶ C ⨯ C.op := Limits.prod.lift η.h (fst U Δ[1] ≫ D)
  have h : a ≫ twistedArrowProjection C = SSet.ι₁ ≫ b := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, twistedArrowProjection_fst, ha]
      rw [Category.assoc, Limits.prod.lift_fst]
      exact η.h₁.symm
    · rw [Category.assoc, twistedArrowProjection_snd, hd]
      rw [Category.assoc, Limits.prod.lift_snd, ← Category.assoc]
      exact (Category.id_comp D).symm
  let H := exists_cylinderLift_of_rightFibrations (twistedArrowProjection C)
    (rightFibrations_twistedArrowProjection C) a b h
  refine ⟨H.choose, H.choose_spec.1, ?_, ?_⟩
  · rw [← twistedArrowProjection_fst, ← Category.assoc, H.choose_spec.2]
    exact Limits.prod.lift_fst _ _
  · rw [← twistedArrowProjection_snd, ← Category.assoc, H.choose_spec.2]
    exact Limits.prod.lift_snd _ _

/-- Read the transported arrow of the lift at the initial endpoint. -/
def TwistedSourceLift.initial {S₀ S₁ : U ⟶ C} {η : SSet.Homotopy S₀ S₁}
    {D : U ⟶ C.op} {a : U ⟶ twistedArrow C} (m : TwistedSourceLift η D a) :
    U ⟶ twistedArrow C :=
  IntervalCorrespondence.intervalFace U 0 ≫ m.cylinder

@[reassoc]
theorem TwistedSourceLift.initial_source {S₀ S₁ : U ⟶ C} {η : SSet.Homotopy S₀ S₁}
    {D : U ⟶ C.op} {a : U ⟶ twistedArrow C} (m : TwistedSourceLift η D a) :
    m.initial ≫ twistedArrowSource C = S₀ := by
  rw [TwistedSourceLift.initial, Category.assoc, m.source]
  exact η.h₀

@[reassoc]
theorem TwistedSourceLift.initial_target {S₀ S₁ : U ⟶ C} {η : SSet.Homotopy S₀ S₁}
    {D : U ⟶ C.op} {a : U ⟶ twistedArrow C} (m : TwistedSourceLift η D a) :
    m.initial ≫ twistedArrowTarget C = D := by
  rw [TwistedSourceLift.initial, Category.assoc, m.target, ← Category.assoc]
  exact Category.id_comp D

private theorem ordinal_map_comp_apply {d e f : SimplexCategory}
    (i : d ⟶ e) (j : e ⟶ f) (v : C.obj (op f)) :
    C.map i.op (C.map j.op v) = C.map (i ≫ j).op v := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- A twisted edge over a fixed target records the composite of the
source edge with the final arrow. -/
theorem twistedArrow_constTarget_compStruct [C.Quasicategory]
    (σ : (twistedArrow C) _⦋1⦌) {u v w : C _⦋0⦌}
    (first : C.Edge u v) (last : C.Edge v w) (long : C.Edge u w)
    (hFirst : (twistedArrowSource C).app (op ⦋1⦌) σ = first.edge)
    (hTarget : opObjEquiv ((twistedArrowTarget C).app (op ⦋1⦌) σ) = (SSet.Edge.id w).edge)
    (hLast : (twistedArrow C).δ 0 σ = last.edge)
    (hLong : (twistedArrow C).δ 1 σ = long.edge) :
    Nonempty (first.CompStruct last long) := by
  let τ : C _⦋3⦌ := σ
  let a : C _⦋2⦌ := C.δ 3 τ
  let b : C _⦋2⦌ := C.δ 1 τ
  have ha₂ : C.δ 2 a = first.edge := by
    change C.map (SimplexCategory.δ (2 : Fin 3)).op
      (C.map (SimplexCategory.δ (3 : Fin 4)).op τ) = _
    rw [ordinal_map_comp_apply,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) =
        AugmentedSimplexCategory.inl' ⦋1⦌ ⦋1⦌ by decide]
    exact hFirst
  have ha₀ : C.δ 0 a = last.edge := by
    change C.map (SimplexCategory.δ (0 : Fin 3)).op
      (C.map (SimplexCategory.δ (3 : Fin 4)).op τ) = _
    rw [ordinal_map_comp_apply,
      show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) =
        twistedArrowOrdinal.map (SimplexCategory.δ (0 : Fin 2)) by decide]
    exact hLast
  have hb₀ : C.δ 0 b = (SSet.Edge.id w).edge := by
    change C.map (SimplexCategory.δ (0 : Fin 3)).op
      (C.map (SimplexCategory.δ (1 : Fin 4)).op τ) = _
    rw [ordinal_map_comp_apply, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) =
      AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌ by decide]
    exact (twistedArrowTarget_app C σ).symm.trans hTarget
  have hb₁ : C.δ 1 b = long.edge := by
    change C.map (SimplexCategory.δ (1 : Fin 3)).op
      (C.map (SimplexCategory.δ (1 : Fin 4)).op τ) = _
    rw [ordinal_map_comp_apply,
      show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) =
        twistedArrowOrdinal.map (SimplexCategory.δ (1 : Fin 2)) by decide]
    exact hLong
  have hSide : C.δ 2 b = C.δ 1 a := by
    change C.map (SimplexCategory.δ (2 : Fin 3)).op
      (C.map (SimplexCategory.δ (1 : Fin 4)).op τ) =
      C.map (SimplexCategory.δ (1 : Fin 3)).op (C.map (SimplexCategory.δ (3 : Fin 4)).op τ)
    rw [ordinal_map_comp_apply, ordinal_map_comp_apply,
      show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) =
        SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) by decide]
  let middle : C.Edge u w :=
    ⟨C.δ 1 a,
      (show C.δ 1 (C.δ 1 a) = C.δ 1 (C.δ 2 a) by
        change C.map (SimplexCategory.δ (1 : Fin 2)).op
            (C.map (SimplexCategory.δ (1 : Fin 3)).op a) =
          C.map (SimplexCategory.δ (1 : Fin 2)).op (C.map (SimplexCategory.δ (2 : Fin 3)).op a)
        rw [ordinal_map_comp_apply, ordinal_map_comp_apply,
          show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) by decide]).trans
        ((congrArg (C.δ 1) ha₂).trans first.src_eq),
      (show C.δ 0 (C.δ 1 a) = C.δ 0 (C.δ 0 a) by
        change C.map (SimplexCategory.δ (0 : Fin 2)).op
            (C.map (SimplexCategory.δ (1 : Fin 3)).op a) =
          C.map (SimplexCategory.δ (0 : Fin 2)).op (C.map (SimplexCategory.δ (0 : Fin 3)).op a)
        rw [ordinal_map_comp_apply, ordinal_map_comp_apply,
          show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) by decide]).trans
        ((congrArg (C.δ 0) ha₀).trans last.tgt_eq)⟩
  let τ₀ : first.CompStruct last middle := ⟨a, ha₂, ha₀, rfl⟩
  let τ₁ : middle.CompStruct (SSet.Edge.id w) long := ⟨b, hSide, hb₀, hb₁⟩
  apply ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
  exact (SSet.HomotopyCategory.homMk_comp_homMk τ₀).trans (by
    simpa using SSet.HomotopyCategory.homMk_comp_homMk τ₁)

/-- The arrow of the lifted cylinder at any vertex is the composite with
the component of the source homotopy at that same vertex. -/
theorem TwistedSourceLift.initial_compStruct [C.Quasicategory]
    {S₀ S₁ : U ⟶ C} {η : SSet.Homotopy S₀ S₁} {D : U ⟶ C.op}
    {a : U ⟶ twistedArrow C} (m : TwistedSourceLift η D a) (b : U _⦋0⦌)
    (last : C.Edge (S₁.app _ b) (opObjEquiv (D.app _ b)))
    (long : C.Edge (S₀.app _ b) (opObjEquiv (D.app _ b)))
    (hLast : a.app _ b = last.edge) (hLong : m.initial.app _ b = long.edge) :
    Nonempty ((SSet.Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy b).CompStruct last long) := by
  let e := vertexEvaluation b m.cylinder
  let σ := SSet.yonedaEquiv e
  have hFace (i : Fin 2) :
      SSet.stdSimplex.δ i ≫ e = SSet.const b ≫
        IntervalCorrespondence.intervalFace U i.rev ≫ m.cylinder := by
    unfold e vertexEvaluation
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
      ← Category.assoc, IntervalCorrespondence.intervalFace, comp_lift, Category.comp_id,
      SSet.comp_const]
    congr 2
    fin_cases i
    · exact SSet.stdSimplex.δ_zero_eq_const
    · exact SSet.stdSimplex.δ_one_eq_const
  apply twistedArrow_constTarget_compStruct σ _ last long
  · change (twistedArrowSource C).app _ (SSet.yonedaEquiv e) = _
    rw [← SSet.yonedaEquiv_comp]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    rw [simplicialHomotopy_component_yoneda, ← vertexEvaluation_postcomp, m.source]
    rfl
  · change opObjEquiv ((twistedArrowTarget C).app _ (SSet.yonedaEquiv e)) = _
    rw [← SSet.yonedaEquiv_comp, ← vertexEvaluation_postcomp, m.target, vertexEvaluation_fst]
    have hDeg : SSet.yonedaEquiv (SSet.const (X := (Δ[1] : SSet.{u})) (D.app (op ⦋0⦌) b)) =
        (SSet.Edge.id (D.app (op ⦋0⦌) b)).edge := by
      rw [SSet.Edge.id_edge]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hDeg]
    have h := congrArg (fun v ↦ opObjEquiv v.edge)
      (opEdge_id (opObjEquiv (D.app (op ⦋0⦌) b)))
    exact h.symm
  · change (twistedArrow C).δ 0 (SSet.yonedaEquiv e) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hFace]
    change SSet.yonedaEquiv (SSet.const b ≫ IntervalCorrespondence.intervalFace U 1 ≫ m.cylinder) = _
    rw [m.terminal, ← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hLast]
  · change (twistedArrow C).δ 1 (SSet.yonedaEquiv e) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hFace]
    change SSet.yonedaEquiv (SSet.const b ≫ m.initial) = _
    rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hLong]

/-- The intermediate arrows obtained by applying the given right family to
the original evaluation and a composable arrow in the opposite parameter. -/
def ProductAdjointFamily.twistedEvaluationArrow {mul : C ⊗ C ⟶ C}
    [C.Quasicategory] (P : ProductAdjointFamily mul) {B : SSet.{u}} (Y : B ⟶ C)
    (a : U ⟶ twistedArrow C) (b : U ⟶ twistedArrow B.op) : U ⟶ twistedArrow C :=
  lift a b ≫ twistedPair C B.op ≫
    twistedMap ((C ◁ opFunctor.map Y) ≫ rightFamily (P.paired ≫ rightEndpoint C C))

/-- The source of the intermediate arrow with the first factor held at
its given diagram on the chart. -/
@[reassoc]
theorem ProductAdjointFamily.twistedEvaluationArrow_sourceAlong {mul : C ⊗ C ⟶ C}
    [C.Quasicategory] (P : ProductAdjointFamily mul) {B : SSet.{u}} (Y : B ⟶ C)
    (z : U ⟶ C) (d : U ⟶ T B) (a : U ⟶ twistedArrow C) (b : U ⟶ twistedArrow B.op)
    (ha : a ≫ twistedArrowSource C = lift z (d ≫ tgt B ≫ Y) ≫ mul)
    (hb : b ≫ twistedArrowSource B.op = d ≫ src B) :
    P.twistedEvaluationArrow Y a b ≫ twistedArrowSource C = P.twistedEvaluationSourceAlong Y z d := by
  simp only [twistedEvaluationArrow, Category.assoc, twistedMap_source,
    twistedPair_source_assoc, ha, hb]
  rw [← Category.assoc, lift_whiskerLeft]
  rfl

@[reassoc]
theorem ProductAdjointFamily.twistedEvaluationArrow_source {mul : C ⊗ C ⟶ C}
    [C.Quasicategory] (P : ProductAdjointFamily mul) {B : SSet.{u}} (Z Y : B ⟶ C)
    (d : U ⟶ T B) (a : U ⟶ twistedArrow C) (b : U ⟶ twistedArrow B.op)
    (ha : a ≫ twistedArrowSource C = d ≫ tgt B ≫ lift Z Y ≫ mul)
    (hb : b ≫ twistedArrowSource B.op = d ≫ src B) :
    P.twistedEvaluationArrow Y a b ≫ twistedArrowSource C =
      d ≫ P.twistedEvaluationSource Z Y := by
  simp only [twistedEvaluationArrow, Category.assoc, twistedMap_source,
    twistedPair_source_assoc, ha, hb]
  rw [← Category.assoc, lift_whiskerLeft]
  unfold ProductAdjointFamily.twistedEvaluationSource
  simpa only [Category.assoc] using
    (congrArg (· ≫ rightFamily (P.paired ≫ rightEndpoint C C))
      (comp_lift d (tgt B ≫ lift Z Y ≫ mul) (src B ≫ opFunctor.map Y))).symm

@[reassoc]
theorem ProductAdjointFamily.twistedEvaluationArrow_target {mul : C ⊗ C ⟶ C}
    [C.Quasicategory] (P : ProductAdjointFamily mul) {B : SSet.{u}} (Y : B ⟶ C)
    (x : C _⦋0⦌) (a : U ⟶ twistedArrow C) (b : U ⟶ twistedArrow B.op)
    (ha : a ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x)) :
    P.twistedEvaluationArrow Y a b ≫ twistedArrowTarget C =
      b ≫ twistedArrowTarget B.op ≫ opFunctor.map (opFunctor.map Y ≫ P.exponential x) := by
  let e := CartesianMonoidalCategory.prodComparison opFunctor C B.op
  let k := b ≫ twistedArrowTarget B.op
  let R := rightFamily (P.paired ≫ rightEndpoint C C)
  have hPre :
      lift a b ≫ twistedPair C B.op ≫ twistedArrowTarget (C ⊗ B.op) =
        lift (SSet.const (opObjEquiv.symm x)) k ≫ inv e := by
    apply (cancel_mono e).1
    rw [Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (twistedPair_target a b).trans (congrArg (fun v ↦ lift v k) ha)
  have hGraph : opFunctor.map (lift (SSet.const x) (𝟙 B.op)) =
      lift (SSet.const (opObjEquiv.symm x)) (𝟙 (B.op).op) ≫ inv e := by
    apply (cancel_mono e).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp, lift_fst,
        op_const_map, lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp, lift_snd,
        lift_snd]
      exact SSet.opFunctor.map_id B.op
  have hk : k ≫ opFunctor.map (lift (SSet.const x) (𝟙 B.op)) =
      lift (SSet.const (opObjEquiv.symm x)) k ≫ inv e := by
    rw [hGraph, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  simp only [twistedEvaluationArrow, Category.assoc, twistedMap_target]
  have h := congrArg (· ≫ opFunctor.map ((C ◁ opFunctor.map Y) ≫ R)) (hPre.trans hk.symm)
  simp only [Category.assoc] at h
  rw [h, ← Functor.map_comp, ← Category.assoc (lift (SSet.const x) (𝟙 B.op)),
    lift_whiskerLeft, Category.id_comp]
  unfold ProductAdjointFamily.exponential
  rw [← Category.assoc (opFunctor.map Y), comp_lift,
    SSet.comp_const, Category.comp_id]
  rfl

/-- Restrict a cylinder to the given simplicial parameter. -/
def precomposeEvaluationHomotopy {D : SSet.{u}} {f g : D ⟶ C}
    (η : SSet.Homotopy f g) (d : U ⟶ D) : SSet.Homotopy (d ≫ f) (d ≫ g) :=
  ⟨(d ▷ interval) ≫ η.h,
    (by
      change IntervalCorrespondence.intervalFace U 0 ≫ (d ▷ interval) ≫ η.h = d ≫ f
      rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
      exact congrArg (d ≫ ·) η.h₀),
    (by
      change IntervalCorrespondence.intervalFace U 1 ≫ (d ▷ interval) ≫ η.h = d ≫ g
      rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
      exact congrArg (d ≫ ·) η.h₁),
    (by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨_, h⟩, _⟩
      exact False.elim h)⟩

/-- The mate on the literal chart of the parametrized unit with the second
twisted parameter arrow. The first endpoint is the prescribed original
source, while the second is obtained from the original right family. -/
def ProductAdjointFamily.twistedEvaluationTransport {mul : C ⊗ C ⟶ C}
    [C.Quasicategory] (P : ProductAdjointFamily mul) {B : SSet.{u}} (Z Y : B ⟶ C)
    (d : U ⟶ T B) (a : U ⟶ twistedArrow C) (b : U ⟶ twistedArrow B.op)
    (ha : a ≫ twistedArrowSource C = d ≫ tgt B ≫ lift Z Y ≫ mul)
    (hb : b ≫ twistedArrowSource B.op = d ≫ src B) :
    TwistedSourceLift (precomposeEvaluationHomotopy (P.twistedEvaluationUnit Z Y) d)
      (P.twistedEvaluationArrow Y a b ≫ twistedArrowTarget C)
      (P.twistedEvaluationArrow Y a b) :=
  TwistedSourceLift.ofRightFibration _ _ _ (P.twistedEvaluationArrow_source Z Y d a b ha hb) rfl


/-- Transport with an independent first-factor diagram, so that changing
the second factor leaves the first variable fixed. -/
def ProductAdjointFamily.twistedEvaluationTransportAlong {mul : C ⊗ C ⟶ C}
    [C.Quasicategory] (P : ProductAdjointFamily mul) {B : SSet.{u}} (Y : B ⟶ C)
    (z : U ⟶ C) (d : U ⟶ T B) (a : U ⟶ twistedArrow C) (b : U ⟶ twistedArrow B.op)
    (ha : a ≫ twistedArrowSource C = lift z (d ≫ tgt B ≫ Y) ≫ mul)
    (hb : b ≫ twistedArrowSource B.op = d ≫ src B) :
    TwistedSourceLift (P.twistedEvaluationUnitAlong Y z d)
      (P.twistedEvaluationArrow Y a b ≫ twistedArrowTarget C)
      (P.twistedEvaluationArrow Y a b) :=
  TwistedSourceLift.ofRightFibration _ _ _ (P.twistedEvaluationArrow_sourceAlong Y z d a b ha hb) rfl

/-- Apply the actual multiplication to a homotopy of the second factor
while the first factor is kept strictly fixed. -/
def fixedFirstProductHomotopy {mul : C ⊗ C ⟶ C} (z : U ⟶ C) {y₀ y₁ : U ⟶ C}
    (η : SSet.Homotopy y₀ y₁) :
    SSet.Homotopy (lift z y₀ ≫ mul) (lift z y₁ ≫ mul) := by
  refine ⟨lift (fst U Δ[1] ≫ z) η.h ≫ mul, ?_, ?_, ?_⟩
  · have h := η.h₀
    change IntervalCorrespondence.intervalFace U 0 ≫ η.h = y₀ at h
    change IntervalCorrespondence.intervalFace U 0 ≫ (lift (fst U Δ[1] ≫ z) η.h ≫ mul) = _
    rw [← Category.assoc, comp_lift, h]
    simp [IntervalCorrespondence.intervalFace]
  · have h := η.h₁
    change IntervalCorrespondence.intervalFace U 1 ≫ η.h = y₁ at h
    change IntervalCorrespondence.intervalFace U 1 ≫ (lift (fst U Δ[1] ≫ z) η.h ≫ mul) = _
    rw [← Category.assoc, comp_lift, h]
    simp [IntervalCorrespondence.intervalFace]
  · apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨_, h⟩, _⟩
    exact False.elim h

/-- Reindex the actual given evaluation through the multiplication cylinder.
The lift keeps the fixed target and the first argument throughout. -/
def fixedTargetEvaluationReindex {mul : C ⊗ C ⟶ C} [C.Quasicategory] (z : U ⟶ C)
    {y₀ y₁ : U ⟶ C} (η : SSet.Homotopy y₀ y₁) (x : C _⦋0⦌)
    (a : U ⟶ twistedArrow C) (ha : a ≫ twistedArrowSource C = lift z y₁ ≫ mul)
    (hx : a ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x)) :
    TwistedSourceLift (fixedFirstProductHomotopy (mul := mul) z η)
      (SSet.const (opObjEquiv.symm x)) a :=
  TwistedSourceLift.ofRightFibration _ _ _ ha hx

section Chart

variable {B : SSet.{u}}
variable (mul : C ⊗ C ⟶ C) (Z Y : B ⟶ C) (x : C _⦋0⦌)

/-- Labels of the original evaluation mapping family. -/
abbrev fixedTargetEvaluationLabel : B ⟶ C ⨯ C.op :=
  Limits.prod.lift (lift Z Y ≫ mul) (SSet.const (opObjEquiv.symm x))

/-- Base projection of the original evaluation mapping family. -/
abbrev fixedTargetEvaluationProjection :
    MappingFamily (lift Z Y ≫ mul) (SSet.const (opObjEquiv.symm x)) ⟶ B :=
  pullback.snd (twistedArrowProjection C) (fixedTargetEvaluationLabel mul Z Y x)

/-- The evaluation input, pulled first along the positive twisted endpoint
and then along the source of the second twisted parameter arrow. -/
abbrev FixedTargetEvaluationChart :=
  pullback (twistedArrowSource B.op)
    (pullback.snd (fixedTargetEvaluationProjection mul Z Y x) (tgt B) ≫ src B)

namespace FixedTargetEvaluationChart

/-- First parameter arrow of the chart. -/
@[expose] def firstParameter : FixedTargetEvaluationChart mul Z Y x ⟶ T B :=
  pullback.snd _ _ ≫ pullback.snd (fixedTargetEvaluationProjection mul Z Y x) (tgt B)

/-- The specified simplex in the original evaluation mapping family. -/
@[expose] def evaluation : FixedTargetEvaluationChart mul Z Y x ⟶ twistedArrow C :=
  pullback.snd _ _ ≫ pullback.fst (fixedTargetEvaluationProjection mul Z Y x) (tgt B) ≫
    pullback.fst (twistedArrowProjection C) (fixedTargetEvaluationLabel mul Z Y x)

/-- Second parameter arrow of the chart. -/
abbrev secondParameter : FixedTargetEvaluationChart mul Z Y x ⟶ twistedArrow B.op :=
  pullback.fst _ _

theorem evaluation_source :
    evaluation mul Z Y x ≫ twistedArrowSource C =
      firstParameter mul Z Y x ≫ tgt B ≫ lift Z Y ≫ mul := by
  have h : pullback.fst (twistedArrowProjection C) (fixedTargetEvaluationLabel mul Z Y x) ≫
      twistedArrowSource C = fixedTargetEvaluationProjection mul Z Y x ≫ lift Z Y ≫ mul := by
    rw [← twistedArrowProjection_fst, ← Category.assoc, pullback.condition, Category.assoc,
      Limits.prod.lift_fst]
  have hp : pullback.fst (fixedTargetEvaluationProjection mul Z Y x) (tgt B) ≫
      fixedTargetEvaluationProjection mul Z Y x =
      pullback.snd (fixedTargetEvaluationProjection mul Z Y x) (tgt B) ≫ tgt B :=
    pullback.condition
  simp only [evaluation, firstParameter, Category.assoc, h, reassoc_of% hp]

theorem evaluation_target :
    evaluation mul Z Y x ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) := by
  simp only [evaluation, Category.assoc]
  rw [← twistedArrowProjection_snd, ← Category.assoc (pullback.fst _ _) (twistedArrowProjection C),
    pullback.condition, Category.assoc, Limits.prod.lift_snd, SSet.comp_const,
    SSet.comp_const, SSet.comp_const]

theorem parameter_compatibility :
    secondParameter mul Z Y x ≫ twistedArrowSource B.op = firstParameter mul Z Y x ≫ src B := by
  unfold firstParameter
  rw [Category.assoc]
  exact pullback.condition

variable [C.Quasicategory]

/-- The actual lifted mate on the double pullback of the two parameter
arrows and the original evaluation. -/
def transported (P : ProductAdjointFamily mul) :
    FixedTargetEvaluationChart mul Z Y x ⟶ twistedArrow C :=
  (P.twistedEvaluationTransport Z Y (firstParameter mul Z Y x)
    (evaluation mul Z Y x) (secondParameter mul Z Y x) (evaluation_source mul Z Y x)
    (parameter_compatibility mul Z Y x)).initial

@[reassoc]
theorem transported_source (P : ProductAdjointFamily mul) :
    transported mul Z Y x P ≫ twistedArrowSource C = firstParameter mul Z Y x ≫ tgt B ≫ Z :=
  TwistedSourceLift.initial_source _

@[reassoc]
theorem transported_target (P : ProductAdjointFamily mul) :
    transported mul Z Y x P ≫ twistedArrowTarget C =
      secondParameter mul Z Y x ≫ twistedArrowTarget B.op ≫ opFunctor.map (opFunctor.map Y ≫ P.exponential x) := by
  unfold transported
  rw [TwistedSourceLift.initial_target]
  exact P.twistedEvaluationArrow_target Y x _ _ (evaluation_target mul Z Y x)

end FixedTargetEvaluationChart

end Chart

section OrderedParameters

open OrderDual

/-- Composable parameters with the outer two endpoints covariant and
the intermediate endpoint contravariant. -/
abbrev OrderedEvaluationParameters (A : Type u) [PartialOrder A] :=
  {v : A × Aᵒᵈ × A // v.1 ≤ ofDual v.2.1 ∧ ofDual v.2.1 ≤ v.2.2}

/-- The ordinary arrow in the parameter poset obtained by composition. -/
abbrev EvaluationParameterArrow (A : Type u) [PartialOrder A] :=
  {v : A × A // v.1 ≤ v.2}

namespace OrderedEvaluationParameters

variable {A : Type u} [PartialOrder A]

/-- The second factor of the reindexed evaluation. -/
@[expose] def lower : OrderedEvaluationParameters A ⥤ A where
  obj a := a.val.1
  map f := homOfLE (leOfHom f).1

/-- The second factor of the given evaluation. -/
@[expose] def upper : OrderedEvaluationParameters A ⥤ A where
  obj a := a.val.2.2
  map f := homOfLE (leOfHom f).2.2

/-- The intermediate parameter, read in the opposite poset. -/
@[expose] def middle : OrderedEvaluationParameters A ⥤ Aᵒᵖ where
  obj a := op (ofDual a.val.2.1)
  map f := (homOfLE (leOfHom f).2.1).op

/-- The parameter change holding the first factor fixed, from the
reindexed evaluation to the given evaluation. -/
def reindex : lower (A := A) ⟶ upper (A := A) where
  app a := homOfLE (a.property.1.trans a.property.2)
  naturality _ _ _ := Subsingleton.elim _ _

/-- Forget the intermediate parameter and keep the ordinary outer arrow. -/
@[expose] def forgetMiddle : OrderedEvaluationParameters A ⥤ EvaluationParameterArrow A where
  obj a := ⟨(a.val.1, a.val.2.2), a.property.1.trans a.property.2⟩
  map f := homOfLE ⟨(leOfHom f).1, (leOfHom f).2.2⟩

variable (a : EvaluationParameterArrow A)

/-- The ordered parameter triples above a specified ordinary arrow. -/
abbrev Above := {v : OrderedEvaluationParameters A // a ≤ forgetMiddle.obj v}

/-- The possible upper endpoints for triples above the arrow. -/
abbrev UpperAbove := {i : A // a.val.2 ≤ i}

/-- The upper endpoint of a triple above the given arrow. -/
@[expose] def upperAbove : Above a ⥤ UpperAbove a where
  obj v := ⟨v.val.val.2.2, v.property.2⟩
  map f := homOfLE (leOfHom f).2.2

/-- At each upper endpoint use the specified lower endpoint twice. -/
@[expose] def diagonalAbove : UpperAbove a ⥤ Above a where
  obj i := ⟨⟨(a.val.1, toDual a.val.1, i.val), le_rfl, a.property.trans i.property⟩, le_rfl, i.property⟩
  map f := homOfLE ⟨le_rfl, le_rfl, leOfHom f⟩

/-- Replace only the lower endpoint with the fixed lower endpoint. -/
@[expose] def shrinkLowerAbove : Above a ⥤ Above a where
  obj v := ⟨⟨(a.val.1, v.val.val.2.1, v.val.val.2.2),
    v.property.1.trans v.val.property.1, v.val.property.2⟩, le_rfl, v.property.2⟩
  map f := homOfLE ⟨le_rfl, (leOfHom f).2.1, (leOfHom f).2.2⟩

/-- The first step of the contraction keeps the upper parameter fixed. -/
def shrinkLowerAboveToId : shrinkLowerAbove a ⟶ 𝟭 (Above a) where
  app v := homOfLE ⟨v.property.1, le_rfl, le_rfl⟩
  naturality _ _ _ := Subsingleton.elim _ _

/-- The middle endpoint can then be contracted to the same fixed endpoint. -/
def shrinkLowerAboveToDiagonal : shrinkLowerAbove a ⟶ upperAbove a ⋙ diagonalAbove a where
  app v := homOfLE ⟨le_rfl, v.property.1.trans v.val.property.1, le_rfl⟩
  naturality _ _ _ := Subsingleton.elim _ _

@[simp]
theorem diagonalAbove_upperAbove : diagonalAbove a ⋙ upperAbove a = 𝟭 (UpperAbove a) := rfl

@[simp]
theorem shrinkLowerAbove_upperAbove : shrinkLowerAbove a ⋙ upperAbove a = upperAbove a := rfl

@[reassoc]
private theorem nerveMap_comp {J K L : Type u} [SmallCategory J] [SmallCategory K]
    [SmallCategory L] (f : J ⥤ K) (g : K ⥤ L) :
    nerveMap f ≫ nerveMap g = nerveMap (f ⋙ g) :=
  (nerveFunctor.map_comp f.toCatHom g.toCatHom).symm

set_option backward.isDefEq.respectTransparency false in
private theorem nerveNatTransHomotopy_over {J K Q : Type u} [SmallCategory J]
    [SmallCategory K] [PartialOrder Q] {F G : J ⥤ K} (α : F ⟶ G)
    (q : K ⥤ Q) (h : F ⋙ q = G ⋙ q) :
    (nerveNatTransHomotopy α).h ≫ nerveMap q =
      fst (nerve J) Δ[1] ≫ nerveMap F ≫ nerveMap q := by
  apply hom_ext_thinNerve
  rintro ⟨s,t⟩
  let v := ((stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) t).obj 0
  rw [nerveNatTransHomotopy_h, nerveNatTransCylinder_eq]
  apply nerveEquiv.injective
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  have hWhisker : ((nerve J ◁ (stdSimplex.isoNerve.{u} 1).hom).app (op ⦋0⦌)) (s, t) =
      (s, (stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) t) := rfl
  rw [hWhisker, nerveProdComparison_app]
  change q.obj ((natTransCylinderFunctor α).obj (s.obj 0, v)) = q.obj (F.obj (s.obj 0))
  obtain ⟨i⟩ := v
  fin_cases i
  · exact congrArg q.obj (natTransCylinderFunctor_obj_zero α (s.obj 0))
  · exact (congrArg q.obj (natTransCylinderFunctor_obj_one α (s.obj 0))).trans
      (congrArg (fun k : J ⥤ Q ↦ k.obj (s.obj 0)) h).symm

open MorphismProperty

/-- The ordered contraction at the lower endpoint remains a weak equivalence
after any change of the upper endpoint's base. -/
theorem geometric_upperAbove_pullback {Q : SSet.{u}} (g : Q ⟶ nerve (UpperAbove a)) :
    simplicialGeometricWeakEquivalences (pullback.snd (nerveMap (upperAbove a)) g) := by
  let r := nerveMap (upperAbove a)
  let X := pullback r g
  let u : X ⟶ nerve (Above a) := pullback.fst r g
  let p : X ⟶ Q := pullback.snd r g
  let j := nerveMap (diagonalAbove a)
  have hj : j ≫ r = 𝟙 _ := by
    rw [nerveMap_comp, diagonalAbove_upperAbove]
    change nerveFunctor.map (𝟙 (Cat.of (UpperAbove a))) = 𝟙 _
    exact nerveFunctor.map_id _
  let k : Q ⟶ X := pullback.lift (g ≫ j) (𝟙 Q) (by rw [Category.assoc, hj, Category.comp_id,
    Category.id_comp])
  have hk : k ≫ p = 𝟙 Q := pullback.lift_snd _ _ _
  let s := nerveMap (shrinkLowerAbove a)
  have hs : s ≫ r = r := by rw [nerveMap_comp, shrinkLowerAbove_upperAbove]
  let m : X ⟶ X := pullback.lift (u ≫ s) p (by rw [Category.assoc, hs]; exact pullback.condition)
  have liftH {G : Above a ⥤ Above a} (α : shrinkLowerAbove a ⟶ G)
      (αq : shrinkLowerAbove a ⋙ upperAbove a = G ⋙ upperAbove a)
      (f : X ⟶ X) (hfu : f ≫ u = u ≫ nerveMap G) (hfp : f ≫ p = p) :
      Nonempty (SSet.Homotopy m f) := by
    let H₁ := (u ▷ Δ[1]) ≫ (nerveNatTransHomotopy α).h
    let H₂ := fst X Δ[1] ≫ p
    let H := pullback.lift (f := r) (g := g) H₁ H₂ (by
      have hα := nerveNatTransHomotopy_over α (upperAbove a) αq
      dsimp only [H₁, H₂]
      rw [Category.assoc, hα, hs, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
    constructor
    refine ⟨H, ?_, ?_, ?_⟩
    · change IntervalCorrespondence.intervalFace X 0 ≫ H = m
      apply pullback.hom_ext
      · have hα : IntervalCorrespondence.intervalFace (nerve (Above a)) 0 ≫
            (nerveNatTransHomotopy α).h = s := (nerveNatTransHomotopy α).h₀
        simp only [H, H₁, Category.assoc, pullback.lift_fst, m]
        rw [← Category.assoc (IntervalCorrespondence.intervalFace X 0), intervalFace_whiskerRight,
          Category.assoc, hα]
      · simp [H, H₂, m, IntervalCorrespondence.intervalFace]
    · change IntervalCorrespondence.intervalFace X 1 ≫ H = f
      apply pullback.hom_ext
      · have hα : IntervalCorrespondence.intervalFace (nerve (Above a)) 1 ≫
            (nerveNatTransHomotopy α).h = nerveMap G := (nerveNatTransHomotopy α).h₁
        simp only [H, H₁, Category.assoc, pullback.lift_fst]
        rw [← Category.assoc (IntervalCorrespondence.intervalFace X 1), intervalFace_whiskerRight,
          Category.assoc, hα]
        exact hfu.symm
      · simp only [Category.assoc, H, pullback.lift_snd, H₂, IntervalCorrespondence.intervalFace,
          lift_fst_assoc, Category.id_comp]
        exact hfp.symm
    · apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨_, h⟩, _⟩
      exact False.elim h
  have hId : nerveMap (𝟭 (Above a)) = 𝟙 _ :=
    nerveFunctor.map_id (Cat.of (Above a))
  have h₀ := liftH (shrinkLowerAboveToId a)
    (by rw [shrinkLowerAbove_upperAbove, CategoryTheory.Functor.id_comp]) (𝟙 X)
    (by rw [hId, Category.id_comp, Category.comp_id]) (Category.id_comp p)
  have h₁ := liftH (shrinkLowerAboveToDiagonal a)
    (by rw [shrinkLowerAbove_upperAbove, CategoryTheory.Functor.assoc,
      diagonalAbove_upperAbove, CategoryTheory.Functor.comp_id]) (p ≫ k) (by
    rw [Category.assoc]
    change p ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst, ← Category.assoc, ← show u ≫ r = p ≫ g from pullback.condition,
      Category.assoc, nerveMap_comp]) (by rw [Category.assoc, hk, Category.comp_id])
  let F := toKanHomotopyCategory.{u}
  have hW (f : X ⟶ Q) := simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f
  have eqOfH {f₀ f₁ : X ⟶ X} (h : SSet.Homotopy f₀ f₁) : F.map f₀ = F.map f₁ :=
    map_eq_of_homotopy_of_inverts_anodyneExtensions F (fun _ _ _ hi ↦
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions hi)) h
  have hp : F.map p ≫ F.map k = 𝟙 _ := by
    rw [← Functor.map_comp, (eqOfH h₁.some).symm, eqOfH h₀.some, CategoryTheory.Functor.map_id]
  have hq : F.map k ≫ F.map p = 𝟙 _ := by rw [← CategoryTheory.Functor.map_comp, hk, CategoryTheory.Functor.map_id]
  exact (hW p).2 ⟨⟨F.map k, hp, hq⟩⟩

private abbrev PosetAbove {J K : Type u} [PartialOrder J] [PartialOrder K]
    (c : K) (f : J ⥤ K) := {x : J // c ≤ f.obj x}

private def posetAboveInclusion {J K : Type u} [PartialOrder J] [PartialOrder K]
    (c : K) (f : J ⥤ K) : PosetAbove c f ⥤ J where
  obj a := a.val
  map t := homOfLE (leOfHom t)

private def posetAboveStructuredArrowIso {J K : Type u} [PartialOrder J] [PartialOrder K]
    (c : K) (f : J ⥤ K) : Cat.of (PosetAbove c f) ≅ Cat.of (StructuredArrow c f) := by
  let l : PosetAbove c f ⥤ StructuredArrow c f :=
    { obj := fun a ↦ StructuredArrow.mk (homOfLE a.property)
      map := fun t ↦ StructuredArrow.homMk (homOfLE (leOfHom t)) (Subsingleton.elim _ _)
      map_id := fun a ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
      map_comp := fun t u ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _) }
  let r : StructuredArrow c f ⥤ PosetAbove c f :=
    { obj := fun a ↦ ⟨a.right, leOfHom a.hom⟩
      map := fun t ↦ homOfLE (leOfHom t.right) }
  refine ⟨l.toCatHom, r.toCatHom, ?_, ?_⟩
  · apply Cat.Hom.ext
    change l ⋙ r = 𝟭 (PosetAbove c f)
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  · apply Cat.Hom.ext
    change r ⋙ l = 𝟭 (StructuredArrow c f)
    refine CategoryTheory.Functor.ext (fun a ↦ StructuredArrow.obj_ext _ _ rfl (Subsingleton.elim _ _)) ?_
    intro _ _ _
    apply StructuredArrow.hom_ext
    exact Subsingleton.elim _ _

private abbrev nerveAboveIso {J K : Type u} [PartialOrder J] [PartialOrder K]
    (c : K) (f : J ⥤ K) : nerve (PosetAbove c f) ≅ pullback (nerveMap f)
      (simplicialUndercategoryProjection (SSet.const (nerveVertex c) : Δ[0] ⟶ nerve K)) :=
  nerveFunctor.mapIso (posetAboveStructuredArrowIso c f) ≪≫ nerveStructuredArrowIso f c

@[reassoc]
private theorem nerveAboveIso_fst {J K : Type u} [PartialOrder J] [PartialOrder K]
    (c : K) (f : J ⥤ K) :
    (nerveAboveIso c f).hom ≫ pullback.fst _ _ = nerveMap (posetAboveInclusion c f) := by
  change nerveMap ((posetAboveStructuredArrowIso c f).hom.toFunctor) ≫
      nerveStructuredArrowToPullback f c ≫ pullback.fst _ _ = _
  rw [nerveStructuredArrowToPullback_fst, nerveMap_comp]
  rfl

private theorem nerveMap_id (J : Type u) [SmallCategory J] :
    nerveMap (𝟭 J) = 𝟙 (nerve J) :=
  nerveFunctor.map_id (Cat.of J)

private def nervePosetUnderIso {J : Type u} [PartialOrder J] (c : J) :
    nerve {x : J // c ≤ x} ≅
      simplicialUndercategory (SSet.const (nerveVertex c) : Δ[0] ⟶ nerve J) := by
  let g := simplicialUndercategoryProjection (SSet.const (nerveVertex c) : Δ[0] ⟶ nerve J)
  have h : IsIso (pullback.snd (nerveMap (𝟭 J)) g) := by rw [nerveMap_id]; infer_instance
  exact nerveAboveIso c (𝟭 J) ≪≫ asIso (pullback.snd (nerveMap (𝟭 J)) g)

@[reassoc]
private theorem nervePosetUnderIso_projection {J : Type u} [PartialOrder J] (c : J) :
    (nervePosetUnderIso c).hom ≫ simplicialUndercategoryProjection
      (SSet.const (nerveVertex c) : Δ[0] ⟶ nerve J) = nerveMap (posetAboveInclusion c (𝟭 J)) := by
  change (nerveAboveIso c (𝟭 J)).hom ≫ pullback.snd _ _ ≫ _ = _
  let g := simplicialUndercategoryProjection (SSet.const (nerveVertex c) : Δ[0] ⟶ nerve J)
  have hg : pullback.fst (nerveMap (𝟭 J)) g ≫ nerveMap (𝟭 J) =
      pullback.fst (nerveMap (𝟭 J)) g :=
    (congrArg ((pullback.fst (nerveMap (𝟭 J)) g) ≫ ·) (nerveMap_id J)).trans (Category.comp_id _)
  rw [← pullback.condition, hg, nerveAboveIso_fst]

private theorem mono_simplicialUndercategoryProjection_nerve_poset {J : Type u} [PartialOrder J] (c : J) :
    Mono (simplicialUndercategoryProjection (SSet.const (nerveVertex c) : Δ[0] ⟶ nerve J)) := by
  let r := nerveMap (posetAboveInclusion c (𝟭 J))
  have hr : Mono r := by
    apply (NatTrans.mono_iff_mono_app _).2
    rintro ⟨n⟩
    apply (mono_iff_injective _).2
    intro x y h
    apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
    intro i
    exact Subtype.ext (congrArg (fun t : ComposableArrows J n.len ↦ t.obj i) h)
  let e := nervePosetUnderIso c
  have h : e.inv ≫ r = simplicialUndercategoryProjection
      (SSet.const (nerveVertex c) : Δ[0] ⟶ nerve J) := by
    change e.inv ≫ nerveMap (posetAboveInclusion c (𝟭 J)) = _
    rw [← nervePosetUnderIso_projection c]
    exact Iso.inv_hom_id_assoc e _
  rw [← h]
  infer_instance

/-- The upper endpoint of an ordinary parameter arrow. -/
@[expose] def arrowUpper : EvaluationParameterArrow A ⥤ A where
  obj a := a.val.2
  map f := homOfLE (leOfHom f).2

/-- The lower endpoint of an ordinary parameter arrow. -/
@[expose] def arrowLower : EvaluationParameterArrow A ⥤ A where
  obj a := a.val.1
  map f := homOfLE (leOfHom f).1

/-- The ordinary moving parameter arrow. -/
def ordinaryReindex : arrowLower (A := A) ⟶ arrowUpper (A := A) where
  app a := homOfLE a.property
  naturality _ _ _ := Subsingleton.elim _ _

@[simp]
theorem forgetMiddle_arrowUpper : forgetMiddle (A := A) ⋙ arrowUpper = upper := rfl

/-- Pull both ordinary parameter charts back along the actual upper
evaluation and forget the middle parameter over that evaluation. -/
def forgetMiddleOverUpper {E : SSet.{u}} (r : E ⟶ nerve A) :
    pullback (nerveMap (upper (A := A))) r ⟶ pullback (nerveMap arrowUpper) r :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap forgetMiddle) (pullback.snd _ _) (by
    rw [Category.assoc, nerveMap_comp, forgetMiddle_arrowUpper, pullback.condition])

@[reassoc (attr := simp)]
theorem forgetMiddleOverUpper_fst {E : SSet.{u}} (r : E ⟶ nerve A) :
    forgetMiddleOverUpper r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap forgetMiddle :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem forgetMiddleOverUpper_snd {E : SSet.{u}} (r : E ⟶ nerve A) :
    forgetMiddleOverUpper r ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

theorem isPullback_forgetMiddleOverUpper {E : SSet.{u}} (r : E ⟶ nerve A) :
    IsPullback (forgetMiddleOverUpper r) (pullback.fst _ _)
      (pullback.fst _ _) (nerveMap forgetMiddle) := by
  refine IsPullback.of_right ?_ (forgetMiddleOverUpper_fst r)
    (IsPullback.of_hasPullback (nerveMap arrowUpper) r).flip
  rw [forgetMiddleOverUpper_snd, nerveMap_comp, forgetMiddle_arrowUpper]
  exact (IsPullback.of_hasPullback (nerveMap upper) r).flip

private theorem undercategoryProjection_transport {X T : SSet.{u}} {f g : T ⟶ X} (h : f = g) :
    eqToHom (congrArg simplicialUndercategory h) ≫ simplicialUndercategoryProjection g =
      simplicialUndercategoryProjection f := by
  subst g
  simp

private def undercategoryPullbackTransport {P X T : SSet.{u}} (r : P ⟶ X)
    {f g : T ⟶ X} (h : f = g) :
    pullback r (simplicialUndercategoryProjection f) ≅
      pullback r (simplicialUndercategoryProjection g) := by
  subst g
  exact Iso.refl _

@[reassoc]
private theorem undercategoryPullbackTransport_fst {P X T : SSet.{u}} (r : P ⟶ X)
    {f g : T ⟶ X} (h : f = g) :
    (undercategoryPullbackTransport r h).hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  subst g
  exact Category.id_comp _

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the intermediate parameter is cofinal after pulling back
the upper endpoint along an arbitrary quasicategory. -/
theorem isCofinal_forgetMiddleOverUpper {E : SSet.{u}} [E.Quasicategory] (r : E ⟶ nerve A) :
    HigherToposTheory.IsCofinal (forgetMiddleOverUpper r) := by
  let f := nerveMap (arrowUpper (A := A))
  let D := pullback f r
  let q := forgetMiddleOverUpper r
  let fD : D ⟶ nerve (EvaluationParameterArrow A) := pullback.fst f r
  let eD : D ⟶ E := pullback.snd f r
  have : InnerFibration eD := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback f r) (innerFibration_nerveMap arrowUpper).mem)
  let : D.Quasicategory := quasicategory_of_innerFibration eD
  apply (isCofinal_iff_isWeaklyContractible_pullback q).2
  intro z
  let v : (Δ[0] : SSet.{u}) ⟶ D := SSet.const z
  obtain ⟨a, ha⟩ := nerveVertex_surjective (fD.app (op ⦋0⦌) z)
  have hv : v ≫ fD = SSet.const (nerveVertex a) := by rw [show v = SSet.const z from rfl, SSet.const_comp, ha]
  let i := a.val.2
  have hi : (v ≫ fD) ≫ f = SSet.const (nerveVertex i) := by
    rw [hv, SSet.const_comp]
    rfl
  let L := simplicialUndercategory v
  let F₀ := simplicialUndercategory (v ≫ fD)
  let E₀ := simplicialUndercategory (v ≫ eD)
  let B₀ := simplicialUndercategory ((v ≫ fD) ≫ f)
  let lF : L ⟶ F₀ := simplicialUndercategoryPostcomp v fD
  let lE : L ⟶ E₀ := simplicialUndercategoryPostcomp v eD
  let fB : F₀ ⟶ B₀ := simplicialUndercategoryPostcomp (v ≫ fD) f
  let eB : E₀ ⟶ B₀ := simplicialUndercategoryChange (v ≫ eD) (𝟙 _) r (by
    rw [Category.id_comp, Category.assoc, ← pullback.condition, ← Category.assoc])
  have pbU : IsPullback lF lE fB eB := isPullback_postcomp (IsPullback.of_hasPullback f r) v
  have hproj : lF ≫ simplicialUndercategoryProjection (v ≫ fD) =
      simplicialUndercategoryProjection v ≫ fD :=
    by
      change simplicialUndercategoryChange v (𝟙 _) fD (by simp) ≫ _ = _
      rw [simplicialUndercategoryChange_projection]
  let uIso : nerve (Above a) ≅ pullback (nerveMap forgetMiddle)
      (simplicialUndercategoryProjection (v ≫ fD)) :=
    nerveAboveIso a forgetMiddle ≪≫ undercategoryPullbackTransport _ hv.symm
  let uP : nerve (Above a) ⟶ nerve (OrderedEvaluationParameters A) := uIso.hom ≫ pullback.fst _ _
  let uF : nerve (Above a) ⟶ F₀ := uIso.hom ≫ pullback.snd _ _
  have huP : uP = nerveMap (posetAboveInclusion a forgetMiddle) := by
    simp only [uP, uIso, Iso.trans_hom, Category.assoc, undercategoryPullbackTransport_fst,
      ]
    exact nerveAboveIso_fst a forgetMiddle
  have pbF : IsPullback uP uF (nerveMap forgetMiddle)
      (simplicialUndercategoryProjection (v ≫ fD)) :=
    IsPullback.of_iso_pullback ⟨by
      dsimp only [uP, uF]
      rw [Category.assoc, pullback.condition, Category.assoc]⟩ uIso rfl rfl
  let bIso : nerve (UpperAbove a) ≅ B₀ := nervePosetUnderIso i ≪≫
    eqToIso (congrArg simplicialUndercategory hi.symm)
  let πB := simplicialUndercategoryProjection ((v ≫ fD) ≫ f)
  let πF := simplicialUndercategoryProjection (v ≫ fD)
  have hπB : bIso.hom ≫ πB = nerveMap (posetAboveInclusion i (𝟭 A)) := by
    change (nervePosetUnderIso i).hom ≫ eqToHom (congrArg simplicialUndercategory hi.symm) ≫ _ = _
    rw [undercategoryProjection_transport hi.symm, nervePosetUnderIso_projection]
  have hMo : Mono πB := by
    change Mono (simplicialUndercategoryProjection ((v ≫ fD) ≫ f))
    rw [hi]
    exact mono_simplicialUndercategoryProjection_nerve_poset i
  have hu : uF ≫ fB = nerveMap (upperAbove a) ≫ bIso.hom := by
    apply (cancel_mono πB).1
    change uF ≫ fB ≫ πB = nerveMap (upperAbove a) ≫ bIso.hom ≫ πB
    have hfB : fB ≫ πB = πF ≫ f := by
      change simplicialUndercategoryPostcomp (v ≫ fD) f ≫ πB = _
      rw [simplicialUndercategoryPostcomp, simplicialUndercategoryChange_projection]
    rw [hfB, hπB, ← Category.assoc uF, ← pbF.w, Category.assoc, huP]
    change nerveMap (posetAboveInclusion a forgetMiddle) ≫ nerveMap forgetMiddle ≫ nerveMap arrowUpper = _
    rw [nerveMap_comp, forgetMiddle_arrowUpper, nerveMap_comp, nerveMap_comp]
    rfl
  let M := pullback (uF ≫ fB) eB
  let mU : M ⟶ nerve (Above a) := pullback.fst _ _
  let mE : M ⟶ E₀ := pullback.snd _ _
  let mL : M ⟶ L := pbU.lift (mU ≫ uF) mE (by rw [Category.assoc]; exact pullback.condition)
  have pbM : IsPullback mU mL uF lF := by
    refine IsPullback.of_bot ?_ ?_ pbU
    · rw [pbU.lift_snd]
      exact IsPullback.of_hasPullback _ _
    · exact pbU.lift_fst _ _ _ |>.symm
  have mWeak : HigherToposTheory.IsWeaklyContractible M := by
    let h := eB ≫ bIso.inv
    let pb := IsPullback.of_hasPullback (nerveMap (upperAbove a)) h
    have hh : IsPullback (pullback.fst (nerveMap (upperAbove a)) h)
        (pullback.snd (nerveMap (upperAbove a)) h) (uF ≫ fB) eB := by
      have hb : IsPullback (𝟙 E₀) h eB bIso.hom :=
        IsPullback.of_horiz_isIso_mono ⟨by simp [h]⟩
      have hp := pb.paste_vert hb.flip
      rwa [← hu, Category.comp_id] at hp
    let em := hh.isoPullback
    have hE : HigherToposTheory.IsWeaklyContractible E₀ := by
      change HigherToposTheory.IsWeaklyContractible (simplicialUndercategory (v ≫ eD))
      rw [show v = SSet.const z from rfl, SSet.const_comp]
      exact isWeaklyContractible_simplicialUndercategory_vertex _
    exact (isWeaklyContractible_iff_of_iso em).1
      ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (geometric_upperAbove_pullback a h)).2 hE)
  have eM := pbM.paste_horiz pbF
  have eP := (IsPullback.of_hasPullback q (simplicialUndercategoryProjection v)).paste_horiz
    (isPullback_forgetMiddleOverUpper r).flip
  rw [← hproj] at eP
  let e : M ≅ pullback q (simplicialUndercategoryProjection v) :=
    eM.isoPullback ≪≫ eP.isoPullback.symm
  exact (isWeaklyContractible_iff_of_iso e).1 mWeak

end OrderedEvaluationParameters

end OrderedParameters

section OppositeTwist

open AugmentedSimplexCategory

/-- Opposing the ambient simplicial set interchanges both blocks of the
actual twisted arrow while retaining its simplicial parameter. -/
def twistedArrowOppositeIso (X : SSet.{u}) : twistedArrow X ≅ twistedArrow X.op :=
  NatIso.ofComponents (fun d ↦
    Equiv.toIso (opObjEquiv (X := X) (n := op (twistedArrowOrdinal.obj d.unop))).symm) (by
    rintro ⟨d⟩ ⟨e⟩ f
    apply ConcreteCategory.hom_ext
    intro a
    apply opObjEquiv.injective
    change X.map (twistedArrowOrdinal.map f.unop).op a =
      X.map (SimplexCategory.rev.map (twistedArrowOrdinal.map f.unop)).op a
    rw [twistedOrdinal_rev])

private theorem rev_inl_self (d : SimplexCategory) :
    SimplexCategory.rev.map (inl' d d) = inr' d d := by
  ext j
  suffices h : (SimplexCategory.rev.map (inl' d d)).toOrderHom j = (inr' d d).toOrderHom j from
    congrArg Fin.val h
  change Fin (d.len + 1) at j
  rw [SimplexCategory.rev_map_apply]
  calc
    _ = (leftVertex j.rev).rev := congrArg Fin.rev (inl_apply (d := d) j.rev)
    _ = rightVertex j.rev := rev_leftVertex _
    _ = _ := by simpa only [Fin.rev_rev] using (inr_rev_apply (d := d) j.rev).symm

private theorem rev_inr_self (d : SimplexCategory) :
    SimplexCategory.rev.map (inr' d d) = inl' d d := by
  ext j
  suffices h : (SimplexCategory.rev.map (inr' d d)).toOrderHom j = (inl' d d).toOrderHom j from
    congrArg Fin.val h
  change Fin (d.len + 1) at j
  rw [SimplexCategory.rev_map_apply]
  calc
    _ = (rightVertex j).rev := congrArg Fin.rev (inr_rev_apply (d := d) j)
    _ = leftVertex j := rev_rightVertex _
    _ = _ := (inl_apply (d := d) j).symm

@[reassoc]
theorem twistedArrowOppositeIso_source (X : SSet.{u}) :
    (twistedArrowOppositeIso X).hom ≫ twistedArrowSource X.op = twistedArrowTarget X := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro a
  apply opObjEquiv.injective
  change X.map (SimplexCategory.rev.map (inl' d d)).op a =
    opObjEquiv ((twistedArrowTarget X).app (op d) a)
  rw [twistedArrowTarget_app, rev_inl_self]

@[reassoc]
theorem twistedArrowOppositeIso_target (X : SSet.{u}) :
    (twistedArrowOppositeIso X).hom ≫ twistedArrowTarget X.op ≫
      opFunctorCompOpFunctorIso.hom.app X = twistedArrowSource X := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro a
  change opObjEquiv (opObjEquiv ((twistedArrowTarget X.op).app (op d) (opObjEquiv.symm a))) =
    X.map (inl' d d).op a
  let a' : (twistedArrow X.op).obj (op d) := opObjEquiv.symm a
  change opObjEquiv (opObjEquiv ((twistedArrowTarget X.op).app (op d) a')) = _
  rw [twistedArrowTarget_app X.op a']
  change X.map (SimplexCategory.rev.map (inr' d d)).op a = _
  rw [rev_inr_self]

end OppositeTwist

section OrderedTwistedParameters

open OrderDual

namespace OrderedEvaluationParameters

variable {A : Type u} [PartialOrder A]

private def lowerTwistedIndex : OrderedEvaluationParameters A ⥤ Index A where
  obj a := ⟨(a.val.2.1, a.val.1), a.property.1⟩
  map f := homOfLE ⟨(leOfHom f).2.1, (leOfHom f).1⟩

private def upperTwistedIndex : OrderedEvaluationParameters A ⥤ (Index A)ᵒᵖ where
  obj a := op ⟨(toDual a.val.2.2, ofDual a.val.2.1), a.property.2⟩
  map {a b} f := (homOfLE (x := (⟨(toDual b.val.2.2, ofDual b.val.2.1), b.property.2⟩ : Index A))
    (y := ⟨(toDual a.val.2.2, ofDual a.val.2.1), a.property.2⟩) (by
      change a.val.2.2 ≤ b.val.2.2 ∧ ofDual b.val.2.1 ≤ ofDual a.val.2.1
      exact ⟨(leOfHom f).2.2, (leOfHom f).2.1⟩)).op

private def indexToOppositeTwisted :
    nerve (Index A) ⟶ twistedArrow (nerve A).op :=
  (twistedIndexIso A).inv ≫ twistedMap (nerveOpIso A).hom

@[reassoc]
private theorem indexToOppositeTwisted_source :
    indexToOppositeTwisted (A := A) ≫ twistedArrowSource (nerve A).op =
      nerveMap (first (A := A)) ≫ (nerveOpIso A).hom := by
  rw [indexToOppositeTwisted, Category.assoc, twistedMap_source, twistedIndexIso_inv_source_assoc]

@[reassoc]
private theorem indexToOppositeTwisted_target :
    indexToOppositeTwisted (A := A) ≫ twistedArrowTarget (nerve A).op ≫
      opFunctorCompOpFunctorIso.hom.app (nerve A) = nerveMap (second (A := A)) := by
  rw [indexToOppositeTwisted, Category.assoc, ← Category.assoc (twistedMap (nerveOpIso A).hom),
    twistedMap_target, Category.assoc, twistedIndex_second, Iso.inv_hom_id_assoc]

/-- The actual lower parameter arrow, read in the opposite nerve. -/
def lowerTwistedParameter : nerve (OrderedEvaluationParameters A) ⟶ twistedArrow (nerve A).op :=
  nerveMap lowerTwistedIndex ≫ indexToOppositeTwisted

/-- The actual upper parameter arrow, in the variance of the paired unit. -/
def upperTwistedParameter : nerve (OrderedEvaluationParameters A) ⟶ T (nerve A) :=
  nerveMap upperTwistedIndex ≫ (nerveOpIso (Index A)).hom ≫
    opFunctor.map (indexToOppositeTwisted ≫ (twistedArrowOppositeIso (nerve A)).inv)

@[reassoc]
theorem lowerTwistedParameter_source :
    lowerTwistedParameter (A := A) ≫ twistedArrowSource (nerve A).op =
      nerveMap (middle (A := A)) ≫ (nerveOpIso A).hom := by
  rw [lowerTwistedParameter, Category.assoc, indexToOppositeTwisted_source, ← Category.assoc,
    nerveMap_comp]
  rfl

@[reassoc]
theorem lowerTwistedParameter_target :
    lowerTwistedParameter (A := A) ≫ twistedArrowTarget (nerve A).op ≫
      opFunctorCompOpFunctorIso.hom.app (nerve A) = nerveMap (lower (A := A)) := by
  simp only [lowerTwistedParameter, Category.assoc, indexToOppositeTwisted_target, nerveMap_comp]
  rfl

@[reassoc]
theorem upperTwistedParameter_source :
    upperTwistedParameter (A := A) ≫ src (nerve A) =
      nerveMap (middle (A := A)) ≫ (nerveOpIso A).hom := by
  have h :
      (twistedArrowOppositeIso (nerve A)).inv ≫ twistedArrowSource (nerve A) =
        twistedArrowTarget (nerve A).op ≫ opFunctorCompOpFunctorIso.hom.app (nerve A) := by
    rw [← twistedArrowOppositeIso_target, Iso.inv_hom_id_assoc]
  simp only [upperTwistedParameter, src, Category.assoc]
  rw [← Functor.map_comp, Category.assoc, h, indexToOppositeTwisted_target,
    ← nerveMap_op_comp_nerveOpIso_hom, nerveMap_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nerveDoubleOpposite (A : Type u) [PartialOrder A] :
    (nerveOpIso Aᵒᵖ).hom ≫ opFunctor.map (nerveOpIso A).hom ≫
      opFunctorCompOpFunctorIso.hom.app (nerve A) = nerveMap (opOpEquivalence A).functor := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  change Fin (n + 1) at i
  change (opObjEquiv ((nerveOpIso A).hom.app (op ⦋n⦌)
      (opObjEquiv ((nerveOpIso Aᵒᵖ).hom.app (op ⦋n⦌) s)))).obj i = _
  rw [nerveOpIso_hom_app_obj, nerveOpIso_hom_app_obj, Fin.rev_rev]
  rfl

@[reassoc]
theorem upperTwistedParameter_target :
    upperTwistedParameter (A := A) ≫ tgt (nerve A) = nerveMap (upper (A := A)) := by
  have h : (twistedArrowOppositeIso (nerve A)).inv ≫ twistedArrowTarget (nerve A) =
      twistedArrowSource (nerve A).op := by
    rw [← twistedArrowOppositeIso_source, Iso.inv_hom_id_assoc]
  simp only [upperTwistedParameter, tgt, Category.assoc]
  rw [← Functor.map_comp_assoc, Category.assoc, h, indexToOppositeTwisted_source,
    Functor.map_comp, Category.assoc, ← nerveMap_op_comp_nerveOpIso_hom_assoc,
    nerveDoubleOpposite, nerveMap_comp, nerveMap_comp]
  rfl

end OrderedEvaluationParameters

end OrderedTwistedParameters

section ConeEvaluation

open AugmentedSimplexCategory
open LeanFormalizations.Quasicategories

variable {K X : SSet.{u}} (p : K ⟶ X)

private def coneEvaluationSimplex (d : SimplexCategory)
    (a : (leftJoinExtensions p).obj (op d)) (t : K.op.obj (op d)) :
    (twistedArrow X).obj (op d) :=
  SSet.yonedaEquiv (X := X) (n := twistedArrowOrdinal.obj d)
    ((LeanFormalizations.Quasicategories.simplicialJoinStdIso d.len d.len).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((𝟙 (stdSimplex.obj d)) ×ₘ SSet.yonedaEquiv.symm (opObjEquiv t)) ≫
      a.right)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a cone on the actual twisted simplex whose right block lies
in the specified cone base. The target varies contravariantly in that block. -/
def leftJoinExtensionsTwistedEvaluation :
    leftJoinExtensions p ⊗ K.op ⟶ twistedArrow X where
  app d := ↾fun a ↦ coneEvaluationSimplex p d.unop a.1 a.2
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a,t⟩
    obtain ⟨⟨n⟩⟩ := d
    obtain ⟨⟨m⟩⟩ := e
    symm
    change X.map (twistedArrowOrdinal.map f.unop).op (coneEvaluationSimplex p ⦋n⦌ a t) =
      coneEvaluationSimplex p ⦋m⦌ ((leftJoinExtensions p).map f a) (K.op.map f t)
    simp only [coneEvaluationSimplex, SSet.yonedaEquiv_naturality]
    congr 1
    have h : stdSimplex.map (twistedArrowOrdinal.map f.unop) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso n n).inv = (LeanFormalizations.Quasicategories.simplicialJoinStdIso m m).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map f.unop ×ₘ stdSimplex.map (SimplexCategory.rev.map f.unop)) := by
      have h' := congrArg (fun k ↦ (LeanFormalizations.Quasicategories.simplicialJoinStdIso m m).inv ≫ k ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso n n).inv)
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u} f.unop (SimplexCategory.rev.map f.unop))
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h'
      exact h'.symm
    rw [← Category.assoc (stdSimplex.map _) ((LeanFormalizations.Quasicategories.simplicialJoinStdIso n n).inv), h]
    simp only [Category.assoc]
    congr 1
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (_ ×ₘ _) ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (_ ×ₘ _) ≫ a.right =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (_ ×ₘ _) ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (_ ×ₘ _) ≫ a.right
    simp only [← Category.assoc, ← Functor.map_comp, CategoryTheory.prod_comp, Category.comp_id,
      Category.id_comp]
    have hmap : SSet.yonedaEquiv.symm (opObjEquiv (K.op.map f t)) =
        stdSimplex.map (SimplexCategory.rev.map f.unop) ≫ SSet.yonedaEquiv.symm (opObjEquiv t) :=
      (SSet.yonedaEquiv_symm_naturality_left (X := K) (SimplexCategory.rev.map f.unop) (opObjEquiv t)).symm
    rw [hmap]
    rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem leftJoinExtensionsTwistedEvaluation_source :
    leftJoinExtensionsTwistedEvaluation p ≫ twistedArrowSource X =
      fst (leftJoinExtensions p) K.op ≫ leftJoinExtensionsProjection p := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨a,t⟩
  change Under.mk (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[n] : SSet.{u}) K) ⟶ Under.mk p at a
  change X.map (inl' ⦋n⦌ ⦋n⦌).op (coneEvaluationSimplex p ⦋n⦌ a t) =
    SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[n] : SSet.{u}) K ≫ a.right)
  let g : stdSimplex.obj (tensorObjOf ⦋n⦌ ⦋n⦌) ⟶ X :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso n n).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((𝟙 Δ[n]) ×ₘ SSet.yonedaEquiv.symm (opObjEquiv t)) ≫ a.right
  change X.map (inl' ⦋n⦌ ⦋n⦌).op (SSet.yonedaEquiv g) = _
  rw [SSet.yonedaEquiv_naturality (inl' ⦋n⦌ ⦋n⦌) g]
  have h : stdSimplex.map (inl' ⦋n⦌ ⦋n⦌) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso n n).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[n] : SSet.{u}) Δ[n] := by
    rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  dsimp only [g]
  rw [← Category.assoc, h, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem leftJoinExtensionsTwistedEvaluation_target :
    leftJoinExtensionsTwistedEvaluation p ≫ twistedArrowTarget X =
      snd (leftJoinExtensions p) K.op ≫ opFunctor.map p := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨a,t⟩
  change Under.mk (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[n] : SSet.{u}) K) ⟶ Under.mk p at a
  apply opObjEquiv.injective
  change opObjEquiv ((twistedArrowTarget X).app _ (coneEvaluationSimplex p ⦋n⦌ a t)) =
    opObjEquiv ((opFunctor.map p).app _ t)
  rw [twistedArrowTarget_app, opFunctor_map, Equiv.apply_symm_apply]
  let g : stdSimplex.obj (tensorObjOf ⦋n⦌ ⦋n⦌) ⟶ X :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso n n).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((𝟙 Δ[n]) ×ₘ SSet.yonedaEquiv.symm (opObjEquiv t)) ≫ a.right
  change X.map (inr' ⦋n⦌ ⦋n⦌).op (SSet.yonedaEquiv g) = _
  rw [SSet.yonedaEquiv_naturality (inr' ⦋n⦌ ⦋n⦌) g]
  have h : stdSimplex.map (inr' ⦋n⦌ ⦋n⦌) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso n n).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[n] : SSet.{u}) Δ[n] := by
    rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  dsimp only [g]
  have ha : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[n] : SSet.{u}) K ≫ a.right = p := Under.w a
  rw [← Category.assoc, h, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
    ha, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the specified cone base commutes with its varying
twisted-arrow evaluation. -/
theorem leftJoinExtensionsTwistedEvaluation_restrict {L : SSet.{u}} (f : L ⟶ K) :
    (leftJoinExtensionsRestrict f p ▷ L.op) ≫ leftJoinExtensionsTwistedEvaluation (f ≫ p) =
      (leftJoinExtensions p ◁ opFunctor.map f) ≫ leftJoinExtensionsTwistedEvaluation p := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨a,t⟩
  change coneEvaluationSimplex (f ≫ p) ⦋n⦌ ((leftJoinExtensionsRestrict f p).app _ a) t =
    coneEvaluationSimplex p ⦋n⦌ a ((opFunctor.map f).app _ t)
  have h : SSet.yonedaEquiv.symm (opObjEquiv ((opFunctor.map f).app _ t)) =
      SSet.yonedaEquiv.symm (opObjEquiv t) ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      opFunctor_map, Equiv.apply_symm_apply]
  unfold coneEvaluationSimplex
  rw [h]
  congr 1
  change _ ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (_ ×ₘ _) ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (_ ×ₘ _) ≫ a.right = _
  congr 1
  rw [← Category.assoc, ← Functor.map_comp, CategoryTheory.prod_comp, Category.id_comp]

/-- The map to the opposite of the standard point. -/
abbrev atOppositePoint {A : SSet.{u}} :
    A ⟶ (Δ[0] : SSet.{u}).op :=
  stdSimplex.isTerminalObj₀.from A ≫ (stdSimplex.opIso ⦋0⦌).inv

set_option backward.isDefEq.respectTransparency false in
/-- For a one-point cone base this is exactly the fixed-target comparison
used on strict twisted-arrow fibers. -/
theorem leftJoinExtensionsTwistedEvaluation_point (y : X _⦋0⦌) :
    lift (𝟙 (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))) atOppositePoint ≫
      leftJoinExtensionsTwistedEvaluation (SSet.const y) = pointOvercategoryToTwistedArrow y := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  let t := (atOppositePoint : leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      (Δ[0] : SSet.{u}).op).app (op ⦋n⦌) a
  change (leftJoinExtensionsTwistedEvaluation (SSet.const y)).app (op ⦋n⦌)
    ((lift (𝟙 _) atOppositePoint).app (op ⦋n⦌) a) = _
  have ht : (lift (𝟙 _) atOppositePoint).app (op ⦋n⦌) a = (a, t) := by
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (lift_fst (𝟙 _) atOppositePoint) _) a
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (lift_snd (𝟙 _) atOppositePoint) _) a
  rw [ht]
  change coneEvaluationSimplex (SSet.const y) ⦋n⦌ a t = collapseOvercategorySimplex ⦋n⦌ a
  have h : SSet.yonedaEquiv.symm (opObjEquiv t) =
      stdSimplex.map (collapseToPoint ⦋n⦌) := stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold coneEvaluationSimplex collapseOvercategorySimplex pointOvercategorySimplexMap
  rw [h]
  congr 1
  have h' := congrArg (fun f ↦ (LeanFormalizations.Quasicategories.simplicialJoinStdIso n n).inv ≫ f ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).inv) (LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u} (𝟙 ⦋n⦌) (collapseToPoint ⦋n⦌))
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h'
  rw [show SSet.stdSimplex.{u}.map (𝟙 ⦋n⦌) = 𝟙 (Δ[n] : SSet.{u}) from
    SSet.stdSimplex.{u}.map_id _] at h'
  change (((LeanFormalizations.Quasicategories.simplicialJoinStdIso n n).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((𝟙 Δ[n]) ×ₘ stdSimplex.map (collapseToPoint ⦋n⦌))) ≫ a.right) = _
  rw [h', Category.assoc]
  rw [show collapseTwistedOrdinal.app ⦋n⦌ = tensorHomOf (𝟙 ⦋n⦌) (collapseToPoint ⦋n⦌) from rfl]

private theorem leftJoinExtensionsTwistedEvaluation_point_eq
    {a : (Δ[0] : SSet.{u}) ⟶ X} {y : X _⦋0⦌} (ha : a = SSet.const y) :
    lift (𝟙 (leftJoinExtensions a)) atOppositePoint ≫ leftJoinExtensionsTwistedEvaluation a =
      eqToHom (congrArg leftJoinExtensions ha) ≫ pointOvercategoryToTwistedArrow y := by
  subst a
  rw [eqToHom_refl, Category.id_comp]
  exact leftJoinExtensionsTwistedEvaluation_point y

/-- The evaluation at a specified vertex of the cone base is the usual
comparison from the overcategory at precisely that vertex. -/
theorem leftJoinExtensionsTwistedEvaluation_at (a : (Δ[0] : SSet.{u}) ⟶ K)
    {y : X _⦋0⦌} (ha : a ≫ p = SSet.const y) :
    lift (𝟙 (leftJoinExtensions p)) (atOppositePoint ≫ opFunctor.map a) ≫
        leftJoinExtensionsTwistedEvaluation p =
      leftJoinExtensionsRestrict a p ≫ eqToHom (congrArg leftJoinExtensions ha) ≫
        pointOvercategoryToTwistedArrow y := by
  let r := leftJoinExtensionsRestrict a p
  have h₁ : lift (𝟙 (leftJoinExtensions p)) (atOppositePoint ≫ opFunctor.map a) =
      lift (𝟙 (leftJoinExtensions p)) atOppositePoint ≫ (leftJoinExtensions p ◁ opFunctor.map a) :=
    (lift_whiskerLeft _ _ _).symm
  have h₂ : lift (𝟙 (leftJoinExtensions p)) atOppositePoint ≫ (r ▷ (Δ[0] : SSet.{u}).op) =
      r ≫ lift (𝟙 (leftJoinExtensions (a ≫ p))) atOppositePoint := by
    rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id]
    congr 1
  rw [h₁, Category.assoc, ← leftJoinExtensionsTwistedEvaluation_restrict p a, ← Category.assoc, h₂,
    Category.assoc, leftJoinExtensionsTwistedEvaluation_point_eq ha]

end ConeEvaluation

section Cofinality

open MorphismProperty
open LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary

private theorem twistedTargetFibration [C.Quasicategory] :
    IsCartesianFibration (twistedArrowTarget C) := by
  rw [← twistedArrowProjection_snd]
  apply isCartesianFibration_comp
  · exact ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      ((isRightFibration_iff_rightFibrations _).2 (rightFibrations_twistedArrowProjection C))).1
  · let e := (tensorLeftIsoProd C).app C.op
    have he : e.inv ≫ snd C C.op = Limits.prod.snd := by
      exact (IsLimit.conePointUniqueUpToIso_inv_comp
        (tensorProductIsBinaryProduct C C.op) (limit.isLimit _) (Discrete.mk WalkingPair.right))
    rw [← he]
    have hId : IsBifibration (𝟙 (C ⊗ C.op)) := by
      refine ⟨(isCartesianFibration_of_isIso (𝟙 (C ⊗ C.op))).innerFibration, ?_, ?_⟩
      all_goals
        intro n a f sq _
        exact CommSq.HasLift.mk' ⟨f, by simpa only [Category.comp_id] using sq.w.symm, Category.comp_id _⟩
    have hSnd : IsCartesianFibration (snd C C.op) := by
      simpa only [Category.id_comp] using hId.isCartesianFibration_snd
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso e.inv) hSnd

private theorem twistedTargetFiber_contractible [C.Quasicategory] (y : C _⦋0⦌) :
    HigherToposTheory.IsWeaklyContractible (pullback (twistedArrowTarget C)
      (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ C.op)) := by
  have hPoint : HigherToposTheory.IsWeaklyContractible (Δ[0] : SSet.{u}) := by
    change simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from Δ[0])
    have hId : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hId]
    exact simplicialGeometricWeakEquivalences.id_mem _
  have hSlice : HigherToposTheory.IsWeaklyContractible
      (leftJoinExtensions (SSet.const y : Δ[0] ⟶ C)) := by
    have h := (isFinal_pointOvercategoryIdentity y).rightAnodyneExtensions_point
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_isRightAnodyne
        ((isRightAnodyne_iff_rightAnodyneExtensions _).2 h))).1 hPoint
  have hBlock := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_block y))
  have hTip := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_tip y))
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hTip).1
    ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hBlock).2 hSlice)

/-- The actual twisted-arrow target projection is cofinal after arbitrary
base change. Its literal fibers compare by two trivial fibrations to the
overcategory with the identity as terminal vertex. -/
theorem twistedArrowTarget_baseChange_isCofinal [C.Quasicategory] (g : U ⟶ C.op) :
    HigherToposTheory.IsCofinal (pullback.snd (twistedArrowTarget C) g) := by
  apply isCofinal_of_isCartesianFibration_of_isWeaklyContractible_fibers
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) twistedTargetFibration)
  intro u
  obtain ⟨y, hy⟩ := opObjEquiv.symm.surjective (g.app (op ⦋0⦌) u)
  let i : (Δ[0] : SSet.{u}) ⟶ U := SSet.const u
  let sq := (IsPullback.of_hasPullback (pullback.snd (twistedArrowTarget C) g) i).paste_horiz
    (IsPullback.of_hasPullback (twistedArrowTarget C) g)
  have h : i ≫ g = SSet.const (opObjEquiv.symm y) := by
    rw [SSet.const_comp, hy]
  let e := sq.isoPullback ≪≫ eqToIso
    (congrArg (fun v : (Δ[0] : SSet.{u}) ⟶ C.op ↦ pullback (twistedArrowTarget C) v) h)
  exact (isWeaklyContractible_iff_of_iso e).2 (twistedTargetFiber_contractible y)

/-- A lift across a cofinal chart descends to a map over the original base,
with a coherent homotopy over that base on the chart. -/
theorem exists_coherentLift_of_isCofinal {A B E X : SSet.{u}} (p : X ⟶ B)
    (hp : rightFibrations p) (q : A ⟶ E) (hq : HigherToposTheory.IsCofinal q)
    (b : E ⟶ B) (s : A ⟶ X) (hs : s ≫ p = q ≫ b) :
    ∃ (t : E ⟶ X) (H : A ⊗ coherentIso ⟶ X),
      t ≫ p = b ∧
        lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = q ≫ t ∧
        lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = s ∧
        H ≫ p = fst A coherentIso ≫ q ≫ b := by
  obtain ⟨M, i, r, hi, hr, hq⟩ :=
    (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations q).1 hq
  have hi' : rightAnodyneExtensions i := (isRightAnodyne_iff_rightAnodyneExtensions i).1 hi
  have hrlp : (monomorphisms SSet.{u}).rlp r := by
    rwa [SSet.rlp_monomorphisms]
  let sq : CommSq s i p (r ≫ b) := ⟨by rw [hs, ← Category.assoc, hq]⟩
  let : HasLiftingProperty i p := hi' p hp
  let e := sq.lift
  obtain ⟨j, _, hj, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  have hI : (q ≫ j) ≫ r = i ≫ r := by rw [Category.assoc, hj, Category.comp_id, hq]
  obtain ⟨K, hK₀, hK₁, hK⟩ :=
    SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hrlp hI (rfl : i ≫ r = i ≫ r)
  refine ⟨j ≫ e, K ≫ e, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, show e ≫ p = r ≫ b from sq.fac_right, ← Category.assoc, hj,
      Category.id_comp]
  · rw [← Category.assoc, hK₀, Category.assoc]
  · rw [← Category.assoc, hK₁]
    exact sq.fac_left
  · rw [Category.assoc, show e ≫ p = r ≫ b from sq.fac_right, ← Category.assoc, hK,
      Category.assoc, hq]

end Cofinality

section OrderedDescent

open OrderDual OrderedEvaluationParameters

variable {A : Type u} [PartialOrder A] {E : SSet.{u}}
variable (r : E ⟶ nerve A)

/-- Retain the given evaluation at the upper endpoint and both
composable parameters. -/
abbrev OrderedEvaluationChart :=
  pullback (nerveMap (upper (A := A))) r

/-- Retain the evaluation and the reindexing arrow without choosing its
intermediate parameter. -/
abbrev EvaluationArrowChart :=
  pullback (nerveMap (arrowUpper (A := A))) r

private def diagonalEvaluationArrow : A ⥤ EvaluationParameterArrow A where
  obj i := ⟨(i, i), le_rfl⟩
  map f := homOfLE ⟨leOfHom f, leOfHom f⟩

@[simp]
private theorem diagonalEvaluationArrow_lower :
    diagonalEvaluationArrow (A := A) ⋙ arrowLower = 𝟭 A := rfl

@[simp]
private theorem diagonalEvaluationArrow_upper :
    diagonalEvaluationArrow (A := A) ⋙ arrowUpper = 𝟭 A := rfl

/-- Restrict the ordinary reindexing arrow to the identity at the
parameter of the supplied evaluation. -/
def diagonalEvaluationArrowChart : E ⟶ EvaluationArrowChart r :=
  pullback.lift (r ≫ nerveMap diagonalEvaluationArrow) (𝟙 E) (by
    rw [Category.assoc, nerveMap_comp, diagonalEvaluationArrow_upper, nerveMap_id,
      Category.comp_id, Category.id_comp])

@[reassoc]
theorem diagonalEvaluationArrowChart_lower :
    diagonalEvaluationArrowChart r ≫ pullback.fst _ _ ≫ nerveMap (arrowLower (A := A)) = r := by
  rw [diagonalEvaluationArrowChart, pullback.lift_fst_assoc, Category.assoc,
    nerveMap_comp, diagonalEvaluationArrow_lower, nerveMap_id, Category.comp_id]

variable [C.Quasicategory] {mul : C ⊗ C ⟶ C} (P : ProductAdjointFamily mul)
variable (z : E ⟶ C) (Y : nerve A ⟶ C) (x : C _⦋0⦌)

/-- Labels on the ordinary reindexing chart. The source is unchanged,
and the fixed-target exponential is evaluated at the lower endpoint. -/
@[expose] def evaluationArrowMateLabels : EvaluationArrowChart r ⟶ C ⨯ C.op :=
  Limits.prod.lift (pullback.snd _ _ ≫ z)
    (pullback.fst _ _ ≫ nerveMap arrowLower ≫ Y ≫ oppositeExponential (P.exponential x))

@[reassoc]
theorem diagonalEvaluationArrowChart_mateLabels :
    diagonalEvaluationArrowChart r ≫ evaluationArrowMateLabels r P z Y x =
      Limits.prod.lift z (r ≫ Y ≫ oppositeExponential (P.exponential x)) := by
  apply Limits.prod.hom_ext
  · simp only [evaluationArrowMateLabels, Category.assoc, Limits.prod.lift_fst]
    rw [diagonalEvaluationArrowChart, pullback.lift_snd_assoc, Category.id_comp]
  · simp only [evaluationArrowMateLabels, Category.assoc, Limits.prod.lift_snd,
      diagonalEvaluationArrowChart_lower_assoc]

variable (a : E ⟶ twistedArrow C)
variable (ha : a ≫ twistedArrowSource C = lift z (r ≫ Y) ≫ mul)
variable (hx : a ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x))

omit [C.Quasicategory] in
include ha in
private theorem orderedEvaluation_source :
    (pullback.snd (nerveMap (upper (A := A))) r ≫ a) ≫ twistedArrowSource C =
      lift (pullback.snd _ _ ≫ z)
        ((pullback.fst _ _ ≫ upperTwistedParameter) ≫ tgt (nerve A) ≫ Y) ≫ mul := by
  rw [Category.assoc, ha, ← Category.assoc _ (lift _ _), comp_lift]
  simp only [Category.assoc, upperTwistedParameter_target_assoc]
  rw [← reassoc_of% (pullback.condition (f := nerveMap (upper (A := A))) (g := r))]

private theorem orderedEvaluation_parameter :
    (pullback.fst (nerveMap (upper (A := A))) r ≫ lowerTwistedParameter) ≫
      twistedArrowSource (nerve A).op =
        (pullback.fst _ _ ≫ upperTwistedParameter) ≫ src (nerve A) := by
  simp only [Category.assoc, lowerTwistedParameter_source, upperTwistedParameter_source]

/-- The chosen unit and both literal twisted parameter arrows give one
transport over the full ordered evaluation chart. -/
def orderedEvaluationTransport :
    OrderedEvaluationChart r ⟶ twistedArrow C :=
  (P.twistedEvaluationTransportAlong Y
    (pullback.snd _ _ ≫ z)
    (pullback.fst _ _ ≫ upperTwistedParameter)
    (pullback.snd _ _ ≫ a)
    (pullback.fst _ _ ≫ lowerTwistedParameter)
    (orderedEvaluation_source r z Y a ha) (orderedEvaluation_parameter r)).initial

include hx in
@[reassoc]
theorem orderedEvaluationTransport_projection :
    orderedEvaluationTransport r P z Y a ha ≫ twistedArrowProjection C =
      forgetMiddleOverUpper r ≫ evaluationArrowMateLabels r P z Y x := by
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, twistedArrowProjection_fst, evaluationArrowMateLabels,
      Limits.prod.lift_fst, forgetMiddleOverUpper_snd_assoc, orderedEvaluationTransport,
      TwistedSourceLift.initial_source]
  · simp only [Category.assoc, twistedArrowProjection_snd, evaluationArrowMateLabels,
      Limits.prod.lift_snd, forgetMiddleOverUpper_fst_assoc, orderedEvaluationTransport,
      TwistedSourceLift.initial_target]
    have ht : (pullback.snd (nerveMap (upper (A := A))) r ≫ a) ≫ twistedArrowTarget C =
        SSet.const (opObjEquiv.symm x) := by rw [Category.assoc, hx, SSet.comp_const]
    rw [P.twistedEvaluationArrow_target Y x _ _ ht]
    have hY : opFunctorCompOpFunctorIso.hom.app (nerve A) ≫ Y ≫
        oppositeExponential (P.exponential x) =
        opFunctor.map (opFunctor.map Y ≫ P.exponential x) := by
      unfold oppositeExponential
      have hn : (opFunctor ⋙ opFunctor).map Y ≫ opFunctorCompOpFunctorIso.hom.app C =
          opFunctorCompOpFunctorIso.hom.app (nerve A) ≫ Y :=
        opFunctorCompOpFunctorIso.hom.naturality Y
      rw [Functor.map_comp, ← Functor.comp_map,
        ← Category.assoc (opFunctorCompOpFunctorIso.hom.app (nerve A)) Y,
        ← hn, Category.assoc, Iso.hom_inv_id_app_assoc]
    simp only [Category.assoc, ← hY, lowerTwistedParameter_target_assoc]
    rw [nerveMap_comp_assoc]
    rfl

include hx in
/-- Descend the transport to the actual ordinary reindexing chart, keeping
both labels and the coherent comparison with the ordered lift. -/
theorem exists_evaluationArrowMate [E.Quasicategory] :
    ∃ (m : EvaluationArrowChart r ⟶ twistedArrow C)
      (H : OrderedEvaluationChart r ⊗ coherentIso ⟶ twistedArrow C),
      m ≫ twistedArrowProjection C = evaluationArrowMateLabels r P z Y x ∧
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = forgetMiddleOverUpper r ≫ m ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = orderedEvaluationTransport r P z Y a ha ∧
      H ≫ twistedArrowProjection C =
        fst _ _ ≫ forgetMiddleOverUpper r ≫ evaluationArrowMateLabels r P z Y x :=
  exists_coherentLift_of_isCofinal (twistedArrowProjection C)
    (rightFibrations_twistedArrowProjection C) (forgetMiddleOverUpper r)
    (isCofinal_forgetMiddleOverUpper r) (evaluationArrowMateLabels r P z Y x)
    (orderedEvaluationTransport r P z Y a ha)
    (orderedEvaluationTransport_projection r P z Y x a ha hx)

/-- Over a fixed ordinary parameter, both twisted arrows may be taken
to be the identity of that precise parameter. -/
def orderedEvaluationDiagonalAt {K : SSet.{u}} (i : A) (k : K ⟶ E)
    (hk : k ≫ r = SSet.const (nerveVertex i)) : K ⟶ OrderedEvaluationChart r :=
  pullback.lift (SSet.const (nerveVertex
    (⟨(i, toDual i, i), le_rfl, le_rfl⟩ : OrderedEvaluationParameters A))) k (by
    rw [SSet.const_comp, hk]
    rfl)

@[reassoc]
theorem orderedEvaluationDiagonalAt_snd {K : SSet.{u}} (i : A) (k : K ⟶ E)
    (hk : k ≫ r = SSet.const (nerveVertex i)) :
    orderedEvaluationDiagonalAt r i k hk ≫ pullback.snd _ _ = k :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem orderedEvaluationDiagonalAt_forgetMiddle {K : SSet.{u}} (i : A) (k : K ⟶ E)
    (hk : k ≫ r = SSet.const (nerveVertex i)) :
    orderedEvaluationDiagonalAt r i k hk ≫ forgetMiddleOverUpper r =
      k ≫ diagonalEvaluationArrowChart r := by
  apply pullback.hom_ext
  · simp only [Category.assoc, forgetMiddleOverUpper_fst, orderedEvaluationDiagonalAt,
      diagonalEvaluationArrowChart, pullback.lift_fst_assoc, pullback.lift_fst,
      SSet.const_comp]
    rw [← Category.assoc k, hk, SSet.const_comp]
    rfl
  · simp only [Category.assoc, forgetMiddleOverUpper_snd, orderedEvaluationDiagonalAt_snd,
      diagonalEvaluationArrowChart, pullback.lift_snd, Category.comp_id]

include hx in
/-- The map over the original evaluation has its prescribed labels, and
its restriction to each fixed-parameter domain compares coherently to
the actual diagonal-unit transport. -/
theorem exists_diagonalEvaluationMate [E.Quasicategory] :
    ∃ m : E ⟶ twistedArrow C,
      m ≫ twistedArrowProjection C =
        Limits.prod.lift z (r ≫ Y ≫ oppositeExponential (P.exponential x)) ∧
      ∀ {K : SSet.{u}} (i : A) (k : K ⟶ E) (hk : k ≫ r = SSet.const (nerveVertex i)),
        ∃ H : K ⊗ coherentIso ⟶ twistedArrow C,
          lift (𝟙 K) (SSet.const coherentIso.x₀) ≫ H = k ≫ m ∧
          lift (𝟙 K) (SSet.const coherentIso.x₁) ≫ H =
            orderedEvaluationDiagonalAt r i k hk ≫ orderedEvaluationTransport r P z Y a ha ∧
          H ≫ twistedArrowProjection C = fst K coherentIso ≫ k ≫
            Limits.prod.lift z (r ≫ Y ≫ oppositeExponential (P.exponential x)) := by
  obtain ⟨m, H, hm, h₀, h₁, hH⟩ := exists_evaluationArrowMate r P z Y x a ha hx
  let t := diagonalEvaluationArrowChart r
  refine ⟨t ≫ m, ?_, ?_⟩
  · rw [Category.assoc, hm, diagonalEvaluationArrowChart_mateLabels]
  · intro K i k hk
    let d := orderedEvaluationDiagonalAt r i k hk
    have hFace (v : coherentIso.{u} _⦋0⦌) :
        lift (𝟙 K) (SSet.const v) ≫ (d ▷ coherentIso) =
          d ≫ lift (𝟙 _) (SSet.const v) := by
      rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id, SSet.comp_const]
    refine ⟨(d ▷ coherentIso) ≫ H, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hFace, Category.assoc, h₀,
        orderedEvaluationDiagonalAt_forgetMiddle_assoc]
    · rw [← Category.assoc, hFace, Category.assoc, h₁]
    · rw [Category.assoc, hH, whiskerRight_fst_assoc,
        orderedEvaluationDiagonalAt_forgetMiddle_assoc, diagonalEvaluationArrowChart_mateLabels]

end OrderedDescent

end Transport

end

end HigherToposTheory.WeakExponentialLimit
