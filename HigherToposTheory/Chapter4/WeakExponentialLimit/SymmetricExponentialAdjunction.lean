module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.Comparison
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import LeanFormalizations.Quasicategories.CoherentCylinder

/-!
# Symmetry of the fixed-target exponential

The two transposes use the same chosen product adjoint family. Starting
with the moving identity of the exponential, take its inverse product
transpose, interchange the actual Cartesian factors, and transpose again.
The construction takes place on the entire twisted-arrow index of the
prospective unit.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories
open AugmentedSimplexCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {B C : SSet.{u}} [C.Quasicategory]

private abbrev endpoint (K : SSet.{u}) (t : coherentIso.{u} _⦋0⦌) : K ⟶ K ⊗ coherentIso :=
  lift (𝟙 K) (SSet.const t)

/-- A comparison of the supplied Cartesian multiplication with its interchange,
  over the whole product quasicategory. -/
structure CartesianProductInterchange (mul : C ⊗ C ⟶ C) where
  hom : (C ⊗ C) ⊗ coherentIso.{u} ⟶ C
  source : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ hom = mul
  target : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ hom = (β_ C C).hom ≫ mul

private theorem endpoint_whisker {V W : SSet.{u}} (j : V ⟶ W)
    (t : coherentIso.{u} _⦋0⦌) :
    endpoint V t ≫ j ▷ coherentIso = j ≫ endpoint W t := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

omit [C.Quasicategory] in
private theorem lift_comp_braiding (Z Y : B ⟶ C) :
    lift Z Y ≫ (β_ C C).hom = lift Y Z := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem rev_inl (d : SimplexCategory) :
    SimplexCategory.rev.map (inl' d d) = inr' d d := by
  ext i : 3
  change (SimplexCategory.rev.map (inl' d d)).toOrderHom (a := d) (b := tensorObjOf d d) i =
    (inr' d d).toOrderHom i
  rw [SimplexCategory.rev_map_apply]
  change (((inl' d d).toOrderHom i.rev).rev : Fin ((tensorObjOf d d).len + 1)) =
    (inr' d d).toOrderHom i
  rw [inl'_eval, inr'_eval]
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, SimplexCategory.len_mk]
  omega

private theorem rev_inr (d : SimplexCategory) :
    SimplexCategory.rev.map (inr' d d) = inl' d d := by
  rw [← rev_inl, SimplexCategory.rev_map_rev_map]

private theorem rev_twistedArrowOrdinal_map {d e : SimplexCategory} (f : d ⟶ e) :
    SimplexCategory.rev.map (twistedArrowOrdinal.map f) = twistedArrowOrdinal.map f := by
  have h₀ : inl' d d ≫ twistedArrowOrdinal.map f = f ≫ inl' e e :=
    inl_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e)
      f (SimplexCategory.rev.map f)
  have h₁ : inr' d d ≫ twistedArrowOrdinal.map f = SimplexCategory.rev.map f ≫ inr' e e :=
    inr_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e)
      f (SimplexCategory.rev.map f)
  apply tensorObj_hom_ext (x := .of d) (y := .of d) (z := .of (twistedArrowOrdinal.obj e))
  · have h := congrArg SimplexCategory.rev.map h₁
    rw [Functor.map_comp, Functor.map_comp, rev_inr d, SimplexCategory.rev_map_rev_map] at h
    have h' : inl' d d ≫ SimplexCategory.rev.map (twistedArrowOrdinal.map f) =
        f ≫ SimplexCategory.rev.map (inr' e e) := h
    rw [rev_inr e] at h'
    exact h'.trans h₀.symm
  · have h := congrArg SimplexCategory.rev.map h₀
    rw [Functor.map_comp, Functor.map_comp, rev_inl d] at h
    have h' : inr' d d ≫ SimplexCategory.rev.map (twistedArrowOrdinal.map f) =
        SimplexCategory.rev.map f ≫ SimplexCategory.rev.map (inl' e e) := h
    rw [rev_inl e] at h'
    exact h'.trans h₁.symm

/-- Reversing a twisted arrow interchanges its two endpoint blocks. -/
private def reverseTwistedArrow (X : SSet.{u}) : twistedArrow X ⟶ twistedArrow X.op where
  app _ := ↾fun a ↦ opObjEquiv.symm a
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro a
    change opObjEquiv.symm (X.map (twistedArrowOrdinal.map f.unop).op a) =
      X.op.map (twistedArrowOrdinal.map f.unop).op (opObjEquiv.symm a)
    rw [op_map]
    change opObjEquiv.symm (X.map (twistedArrowOrdinal.map f.unop).op a) =
      opObjEquiv.symm (X.map (SimplexCategory.rev.map (twistedArrowOrdinal.map f.unop)).op a)
    rw [rev_twistedArrowOrdinal_map]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem reverseTwistedArrow_source (X : SSet.{u}) :
    reverseTwistedArrow X ≫ twistedArrowSource X.op = twistedArrowTarget X := by
  ext1 d
  obtain ⟨d⟩ := d
  apply ConcreteCategory.hom_ext
  intro a
  change X.op.map (inl' d d).op (opObjEquiv.symm a) = opObjEquiv.symm (X.map (inr' d d).op a)
  rw [op_map]
  change opObjEquiv.symm (X.map (SimplexCategory.rev.map (inl' d d)).op a) = _
  rw [rev_inl]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem reverseTwistedArrow_target (X : SSet.{u}) :
    reverseTwistedArrow X ≫ twistedArrowTarget X.op ≫ opFunctorCompOpFunctorIso.hom.app X =
      twistedArrowSource X := by
  ext1 d
  obtain ⟨d⟩ := d
  apply ConcreteCategory.hom_ext
  intro a
  change opObjEquiv (X.op.map (inr' d d).op (opObjEquiv.symm a)) = X.map (inl' d d).op a
  rw [op_map]
  change X.map (SimplexCategory.rev.map (inr' d d)).op a = _
  rw [rev_inr]
  rfl

/-- Interchange the original evaluation on a moving pair of factors, keeping
the target of the evaluation fixed at every simplex. -/
theorem CartesianProductInterchange.exists_swappedEvaluationCylinder {mul : C ⊗ C ⟶ C}
    (c : CartesianProductInterchange mul) (Z Y : B ⟶ C) (x : C _⦋0⦌)
    (s : B ⟶ twistedArrow C)
    (hs : s ≫ twistedArrowSource C = lift Z Y ≫ mul)
    (ht : s ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x)) :
    ∃ (t : B ⟶ twistedArrow C) (H : B ⊗ coherentIso ⟶ twistedArrow C),
      t ≫ twistedArrowSource C = lift Y Z ≫ mul ∧
      t ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) ∧
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = s ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = t ∧
      H ≫ twistedArrowSource C = (lift Z Y ▷ coherentIso) ≫ c.hom ∧
      H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) := by
  let j := lift Z Y
  let H := (j ▷ coherentIso.{u}) ≫ c.hom
  let label := prod.lift H (SSet.const (opObjEquiv.symm x))
  have h₀ : endpoint B coherentIso.x₀ ≫ H = j ≫ mul := by
    rw [← Category.assoc, endpoint_whisker, Category.assoc, c.source]
  have h₁ : endpoint B coherentIso.x₁ ≫ H = lift Y Z ≫ mul := by
    rw [← Category.assoc, endpoint_whisker, Category.assoc, c.target, ← Category.assoc,
      lift_comp_braiding]
  have hq : HigherToposTheory.IsCofinal (endpoint B coherentIso.x₀) :=
    isCofinal_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (coherentIso.categoricalEquivalence_cylinder_endpoint B _))
  have h : s ≫ twistedArrowProjection C = endpoint B coherentIso.x₀ ≫ label := by
    apply prod.hom_ext
    · simp only [Category.assoc, twistedArrowProjection_fst, prod.lift_fst, hs, h₀, j, label]
    · simp only [Category.assoc, twistedArrowProjection_snd, prod.lift_snd, ht, SSet.comp_const, label]
  let i := endpoint B coherentIso.x₀
  have : Mono i := mono_of_mono_fac (show i ≫ fst B coherentIso = 𝟙 B from lift_fst _ _)
  have hi := (isRightAnodyne_iff_rightAnodyneExtensions i).1
    ((isCofinal_iff_isRightAnodyne_of_mono i).1 hq)
  let : HasLiftingProperty i (twistedArrowProjection C) :=
    hi _ (rightFibrations_twistedArrowProjection C)
  let sq : CommSq s i (twistedArrowProjection C) label := ⟨h⟩
  have hs' : sq.lift ≫ twistedArrowSource C = H := by
    rw [← twistedArrowProjection_fst, ← Category.assoc, sq.fac_right, prod.lift_fst]
  have ht' : sq.lift ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) := by
    rw [← twistedArrowProjection_snd, ← Category.assoc, sq.fac_right, prod.lift_snd]
  exact ⟨endpoint B coherentIso.x₁ ≫ sq.lift, sq.lift,
    by rw [Category.assoc, hs', h₁], by rw [Category.assoc, ht', SSet.comp_const],
    sq.fac_left, rfl, hs', ht'⟩

/-- Interchange the original evaluation on a moving pair of factors, keeping
the target of the evaluation fixed at every simplex. -/
theorem CartesianProductInterchange.exists_swappedEvaluation {mul : C ⊗ C ⟶ C}
    (c : CartesianProductInterchange mul) (Z Y : B ⟶ C) (x : C _⦋0⦌)
    (s : B ⟶ twistedArrow C)
    (hs : s ≫ twistedArrowSource C = lift Z Y ≫ mul)
    (ht : s ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x)) :
    ∃ t : B ⟶ twistedArrow C,
      t ≫ twistedArrowSource C = lift Y Z ≫ mul ∧
      t ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) := by
  obtain ⟨t, _, h₁, h₂, _⟩ := c.exists_swappedEvaluationCylinder Z Y x s hs ht
  exact ⟨t, h₁, h₂⟩

/-- A map of the original evaluation families that is invertible on their
strict fibers. The direction and vertex action are those of the chosen
product units. -/
structure OriginalProductTransposition {mul : C ⊗ C ⟶ C}
    (F : ProductAdjointFamily mul) (x : C _⦋0⦌) (Z Y : B ⟶ C) where
  comparison : FixedTargetCoherentMate F x Z Y
  pointwise : RightFibrationPointwiseEquivalence
    (Over.homMk (U := Over.mk (pullback.snd (twistedArrowProjection C)
        (prod.lift (lift Z Y ≫ mul) (SSet.const (opObjEquiv.symm x)))))
      (V := Over.mk (pullback.snd (twistedArrowProjection C)
        (prod.lift Z (Y ≫ oppositeExponential (F.exponential x)))))
      comparison.mate.map comparison.mate.over)

/-- An isomorphism of the given mapping families gives the comparison on
all strict fibers. -/
def OriginalProductTransposition.ofIso {mul : C ⊗ C ⟶ C}
    {F : ProductAdjointFamily mul} {x : C _⦋0⦌} {Z Y : B ⟶ C}
    (m : FixedTargetCoherentMate F x Z Y) [IsIso m.mate.map] :
    OriginalProductTransposition F x Z Y where
  comparison := m
  pointwise := by
    intro v
    let p := twistedArrowProjection C
    let a := pullback.snd p (prod.lift (lift Z Y ≫ mul) (SSet.const (opObjEquiv.symm x)))
    let b := pullback.snd p (prod.lift Z (Y ≫ oppositeExponential (F.exponential x)))
    let k := vertexFiberMap a b m.mate.map m.mate.over v
    let : IsIso k := (isPullback_vertexFiberMap a b m.mate.map m.mate.over v).isIso_snd_of_isIso
    exact hasSimplicialHomotopyInverse_of_isIso k

/-- The coherent product transpose in a poset nerve compares the full
mapping families by isomorphism. -/
def OriginalProductTransposition.poset {D : Type u} [PartialOrder D]
    {mul : nerve D ⊗ nerve D ⟶ nerve D} (F : ProductAdjointFamily mul)
    (x : (nerve D) _⦋0⦌) (Z Y : B ⟶ nerve D) : OriginalProductTransposition F x Z Y := by
  let m := F.posetCoherentMate x Z Y
  let : IsIso m.mate.map := by
    change IsIso (F.posetEndMate x Z Y).map
    unfold ProductAdjointFamily.posetEndMate
    infer_instance
  exact OriginalProductTransposition.ofIso m

/-- Invert the specified transpose in the slice, so the inverse retains the
moving source and target of the original evaluation. -/
theorem OriginalProductTransposition.exists_inverseLiftHomotopy {mul : C ⊗ C ⟶ C}
    {F : ProductAdjointFamily mul} {x : C _⦋0⦌} {Z Y : B ⟶ C}
    (c : OriginalProductTransposition F x Z Y) (s : B ⟶ twistedArrow C)
    (hs : s ≫ twistedArrowSource C = Z)
    (ht : s ≫ twistedArrowTarget C = Y ≫ oppositeExponential (F.exponential x)) :
    ∃ (t : B ⟶ twistedArrow C) (h₁ : t ≫ twistedArrowSource C = lift Z Y ≫ mul)
      (h₂ : t ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x)),
      ∃ H : B ⊗ Δ[1] ⟶ twistedArrow C,
        SSet.ι₀ ≫ H = c.comparison.mate.applyLift t h₁ h₂ ∧
        SSet.ι₁ ≫ H = s ∧
        H ≫ twistedArrowProjection C = fst B Δ[1] ≫
          prod.lift Z (Y ≫ oppositeExponential (F.exponential x)) := by
  let p := twistedArrowProjection C
  let g := prod.lift (lift Z Y ≫ mul) (SSet.const (opObjEquiv.symm x))
  let g' := prod.lift Z (Y ≫ oppositeExponential (F.exponential x))
  let f : Over.mk (pullback.snd p g) ⟶ Over.mk (pullback.snd p g') :=
    Over.homMk c.comparison.mate.map c.comparison.mate.over
  have hf : RightFibrationPointwiseEquivalence f := c.pointwise
  obtain ⟨r, _, ⟨H, hH⟩⟩ := ((rightFibrationPointwiseEquivalence_tfae f
      (mappingFamily_rightFibration _ _) (mappingFamily_rightFibration _ _)).out 1 2).1 hf
  have h : s ≫ p = (𝟙 B) ≫ g' := by
    apply prod.hom_ext
    · simp only [Category.assoc, twistedArrowProjection_fst, prod.lift_fst, Category.id_comp, hs, p, g']
    · simp only [Category.assoc, twistedArrowProjection_snd, prod.lift_snd, Category.id_comp, ht, p, g']
  let a := pullback.lift s (𝟙 B) h
  let t := a ≫ r.left ≫ pullback.fst p g
  have hv : a ≫ r.left ≫ pullback.snd p g = 𝟙 B := by
    rw [show r.left ≫ pullback.snd p g = pullback.snd p g' from r.w, pullback.lift_snd]
  have hProj : t ≫ p = g := by
    dsimp only [t]
    calc
      (a ≫ r.left ≫ pullback.fst p g) ≫ p = a ≫ r.left ≫ (pullback.fst p g ≫ p) := by
        simp only [Category.assoc]
      _ = (a ≫ r.left ≫ pullback.snd p g) ≫ g := by simp only [Category.assoc, pullback.condition]
      _ = _ := by rw [hv, Category.id_comp]
  have h₁ : t ≫ twistedArrowSource C = lift Z Y ≫ mul := by
    rw [← twistedArrowProjection_fst, ← Category.assoc, hProj, prod.lift_fst]
  have h₂ : t ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) := by
    rw [← twistedArrowProjection_snd, ← Category.assoc, hProj, prod.lift_snd]
  have he : pullback.lift t (𝟙 B) (hProj.trans (Category.id_comp g).symm) = a ≫ r.left := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc]
    · rw [pullback.lift_snd, Category.assoc, hv]
  refine ⟨t, h₁, h₂,
    ((a ▷ Δ[1]) ≫ H.h ≫ pullback.fst p g'), ?_, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, H.h₀, Over.comp_left]
    unfold EndMate.applyLift
    rw [he]
    simp only [Category.assoc]
    rfl
  · rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁, H.h₁, Over.id_left]
    change a ≫ 𝟙 (pullback p g') ≫ pullback.fst p g' = s
    rw [Category.id_comp, pullback.lift_fst]
  · change ((a ▷ Δ[1]) ≫ H.h ≫ pullback.fst p g') ≫ p = _
    change H.h ≫ pullback.snd p g' = fst _ _ ≫ pullback.snd p g' at hH
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc H.h, hH,
      Category.assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc, pullback.lift_snd_assoc,
      Category.id_comp]

/-- Invert the specified transpose in the slice, so the inverse retains the
moving source and target of the original evaluation. -/
theorem OriginalProductTransposition.exists_inverseLift {mul : C ⊗ C ⟶ C}
    {F : ProductAdjointFamily mul} {x : C _⦋0⦌} {Z Y : B ⟶ C}
    (c : OriginalProductTransposition F x Z Y) (s : B ⟶ twistedArrow C)
    (hs : s ≫ twistedArrowSource C = Z)
    (ht : s ≫ twistedArrowTarget C = Y ≫ oppositeExponential (F.exponential x)) :
    ∃ t : B ⟶ twistedArrow C,
      t ≫ twistedArrowSource C = lift Z Y ≫ mul ∧
      t ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) := by
  obtain ⟨t, h₁, h₂, _⟩ := c.exists_inverseLiftHomotopy s hs ht
  exact ⟨t, h₁, h₂⟩

private abbrev twistedMap {X Y : SSet.{u}} (f : X ⟶ Y) : twistedArrow X ⟶ twistedArrow Y :=
  Functor.whiskerLeft twistedArrowOrdinal.op f

private theorem twistedMap_source {X Y : SSet.{u}} (f : X ⟶ Y) :
    twistedMap f ≫ twistedArrowSource Y = twistedArrowSource X ≫ f := by
  ext1 d
  exact (f.naturality _).symm

private theorem twistedMap_target {X Y : SSet.{u}} (f : X ⟶ Y) :
    twistedMap f ≫ twistedArrowTarget Y = twistedArrowTarget X ≫ opFunctor.map f := by
  ext1 d
  obtain ⟨d⟩ := d
  apply ConcreteCategory.hom_ext
  intro a
  apply opObjEquiv.injective
  change Y.map (inr' d d).op (f.app _ a) = f.app _ (X.map (inr' d d).op a)
  exact (f.naturality_apply _ a).symm

omit [C.Quasicategory] in
private theorem op_oppositeExponential (R : C.op ⟶ C) :
    opFunctor.map (oppositeExponential R) = R ≫ opFunctorCompOpFunctorIso.inv.app C := by
  rw [oppositeExponential, Functor.map_comp]
  exact (opFunctorCompOpFunctorIso.inv.naturality R).symm

/-- The input to the unit is the actual image of the moving twisted arrow
under the chosen exponential. -/
def ProductAdjointFamily.symmetricUnitInput {mul : C ⊗ C ⟶ C}
    (F : ProductAdjointFamily mul) (x : C _⦋0⦌) : twistedArrow C ⟶ twistedArrow C :=
  reverseTwistedArrow C ≫ twistedMap (F.exponential x)

@[reassoc]
theorem ProductAdjointFamily.symmetricUnitInput_source {mul : C ⊗ C ⟶ C}
    (F : ProductAdjointFamily mul) (x : C _⦋0⦌) :
    F.symmetricUnitInput x ≫ twistedArrowSource C = twistedArrowTarget C ≫ F.exponential x := by
  simp only [ProductAdjointFamily.symmetricUnitInput, Category.assoc, twistedMap_source,
    reverseTwistedArrow_source_assoc]

@[reassoc]
theorem ProductAdjointFamily.symmetricUnitInput_target {mul : C ⊗ C ⟶ C}
    (F : ProductAdjointFamily mul) (x : C _⦋0⦌) :
    F.symmetricUnitInput x ≫ twistedArrowTarget C =
      twistedArrowSource C ≫ oppositeExponential (F.exponential x) := by
  simp only [ProductAdjointFamily.symmetricUnitInput, Category.assoc, twistedMap_target]
  rw [← reverseTwistedArrow_target C, oppositeExponential]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

/-- The original two transposes, joined by Cartesian interchange, give a
point in the end for the actual composite of the fixed-target exponential
and its opposite. -/
theorem ProductAdjointFamily.exists_symmetricUnitEnd {mul : C ⊗ C ⟶ C}
    (F : ProductAdjointFamily mul) (x : C _⦋0⦌) (c : CartesianProductInterchange mul)
    (inverse : OriginalProductTransposition F x
      (twistedArrowTarget C ≫ F.exponential x) (twistedArrowSource C))
    (forward : FixedTargetCoherentMate F x
      (twistedArrowSource C) (twistedArrowTarget C ≫ F.exponential x)) :
    Nonempty (Δ[0] ⟶ comparisonEnd (𝟙 C)
      (oppositeExponential (F.exponential x) ≫ F.exponential x)) := by
  let R := F.exponential x
  let Z := twistedArrowSource C
  let Y := twistedArrowTarget C ≫ R
  let s := F.symmetricUnitInput x
  obtain ⟨a, ha, ha'⟩ := inverse.exists_inverseLift s
    (F.symmetricUnitInput_source x) (F.symmetricUnitInput_target x)
  obtain ⟨b, hb, hb'⟩ := c.exists_swappedEvaluation Y Z x a ha ha'
  let t := forward.mate.applyLift b hb hb'
  have hf : t ≫ twistedArrowSource C = twistedArrowSource C ≫ 𝟙 C := by
    rw [Category.comp_id]
    exact forward.mate.applyLift_source b hb hb'
  have hg : t ≫ twistedArrowTarget C =
      twistedArrowTarget C ≫ opFunctor.map (oppositeExponential R ≫ R) := by
    rw [show t ≫ twistedArrowTarget C = Y ≫ oppositeExponential R from
      forward.mate.applyLift_target b hb hb', Functor.map_comp, op_oppositeExponential]
    rfl
  exact ⟨mappingEndPoint t hf hg⟩

private theorem diagramVertex_uncurry {V W : SSet.{u}} (f : V ⟶ W) :
    uncurry (SSet.yonedaEquiv.symm (diagramVertex f)) = fst V Δ[0] ≫ f := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using uncurry_functionSpaceDiagramPoint f Δ[0]

private theorem whisker_face {V : SSet.{u}} (i : Fin 2) :
    V ◁ stdSimplex.δ i = fst V Δ[0] ≫ IntervalCorrespondence.intervalFace V i.rev := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
  · fin_cases i <;>
      simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem cancel_fst_point {V W : SSet.{u}} {g h : V ⟶ W}
    (e : fst V Δ[0] ≫ g = fst V Δ[0] ≫ h) : g = h := by
  have eq := congrArg (lift (𝟙 V) (stdSimplex.isTerminalObj₀.from V) ≫ ·) e
  simpa only [← Category.assoc, lift_fst, Category.id_comp] using eq

private def homotopyOfDiagramEdge {V W : SSet.{u}} {f g : V ⟶ W}
    (e : ((ihom V).obj W).Edge (diagramVertex f) (diagramVertex g)) : SSet.Homotopy f g where
  h := uncurry (SSet.yonedaEquiv.symm e.edge)
  h₀ := by
    have h : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm (diagramVertex f) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e.src_eq
    have hh := congrArg uncurry h
    rw [uncurry_natural_left, whisker_face, diagramVertex_uncurry, Category.assoc] at hh
    exact cancel_fst_point hh
  h₁ := by
    have h : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm (diagramVertex g) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e.tgt_eq
    have hh := congrArg uncurry h
    rw [uncurry_natural_left, whisker_face, diagramVertex_uncurry, Category.assoc] at hh
    exact cancel_fst_point hh
  rel := ((Subcomplex.isInitialBot (X := V)).isInitialObj (tensorRight Δ[1])).hom_ext _ _

/-- Read the end point as a single natural transformation with the prescribed
source and composite target. -/
def ProductAdjointFamily.symmetricUnitOfEnd {mul : C ⊗ C ⟶ C}
    (F : ProductAdjointFamily mul) (x : C _⦋0⦌)
    (readback : EndReadback (𝟙 C) (oppositeExponential (F.exponential x) ≫ F.exponential x))
    (s : Δ[0] ⟶ comparisonEnd (𝟙 C) (oppositeExponential (F.exponential x) ≫ F.exponential x)) :
    AdjunctionUnitTransformation (oppositeExponential (F.exponential x)) (F.exponential x) :=
  homotopyOfDiagramEdge (readback.comparison s)

/-- The component of the coherent unit reads the designated end edge at the
identity, with both endpoint identifications supplied by the readback. -/
theorem ProductAdjointFamily.symmetricUnitOfEnd_component {mul : C ⊗ C ⟶ C}
    (F : ProductAdjointFamily mul) (x : C _⦋0⦌)
    (readback : EndReadback (𝟙 C) (oppositeExponential (F.exponential x) ≫ F.exponential x))
    (s : Δ[0] ⟶ comparisonEnd (𝟙 C) (oppositeExponential (F.exponential x) ≫ F.exponential x))
    (a : C _⦋0⦌) :
    ((F.symmetricUnitOfEnd x readback s).component a).edge =
      MappingEnd.edgeAt s (SSet.Edge.id a).edge := by
  have h : ((readback.comparison s).map (PointwiseIsomorphisms.evaluation C C a)).edge =
      MappingEnd.edgeAt s (SSet.Edge.id a).edge := by
    unfold EndReadback.comparison
    exact readback.atIdentity s a
  rw [← h]
  apply SSet.yonedaEquiv.symm.injective
  rw [AdjunctionUnitTransformation.component_yoneda]
  change IntervalCorrespondence.intervalEdge a ≫ uncurry
      (SSet.yonedaEquiv.symm (readback.comparison s).edge) = _
  change _ = SSet.yonedaEquiv.symm
    ((PointwiseIsomorphisms.evaluation C C a).app (op ⦋1⦌) (readback.comparison s).edge)
  let f := SSet.yonedaEquiv.symm (readback.comparison s).edge
  let ev := PointwiseIsomorphisms.evaluation C C a
  have he : SSet.yonedaEquiv.symm (ev.app (op ⦋1⦌) (readback.comparison s).edge) = f ≫ ev := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    exact congrArg (ev.app (op ⦋1⦌) ·) (Equiv.apply_symm_apply _ _).symm
  change IntervalCorrespondence.intervalEdge a ≫ uncurry f =
    SSet.yonedaEquiv.symm (ev.app (op ⦋1⦌) (readback.comparison s).edge)
  rw [he]
  dsimp only [ev]
  simp only [uncurry_eq, PointwiseIsomorphisms.evaluation, IntervalCorrespondence.intervalEdge,
    ← Category.assoc, lift_whiskerLeft, SSet.comp_const, Category.id_comp, comp_lift, Category.comp_id]

private theorem interchange_at_posetVertex {D : Type u} [PartialOrder D]
    {mul : nerve D ⊗ nerve D ⟶ nerve D} (c : CartesianProductInterchange mul)
    (v : (nerve D ⊗ nerve D) _⦋0⦌) :
    mul.app (op ⦋0⦌) v = ((β_ (nerve D) (nerve D)).hom ≫ mul).app (op ⦋0⦌) v := by
  have endpoint_app (t : coherentIso.{u} _⦋0⦌) :
      (endpoint (nerve D ⊗ nerve D) t).app (op ⦋0⦌) v = (v, t) := by
    apply Prod.ext
    · exact congrArg (fun (f : nerve D ⊗ nerve D ⟶ nerve D ⊗ nerve D) ↦ f.app (op ⦋0⦌) v)
        (lift_fst (𝟙 (nerve D ⊗ nerve D)) (SSet.const t))
    · have h := congrArg (fun (f : nerve D ⊗ nerve D ⟶ coherentIso.{u}) ↦ f.app (op ⦋0⦌) v)
        (lift_snd (𝟙 (nerve D ⊗ nerve D)) (SSet.const t))
      have hc := SSet.yonedaEquiv_comp (SSet.const v : Δ[0] ⟶ nerve D ⊗ nerve D)
        (SSet.const t : nerve D ⊗ nerve D ⟶ coherentIso.{u})
      rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
      exact h.trans hc.symm
  have path {a b : coherentIso.{u} _⦋0⦌} (e : coherentIso.Edge a b) :
      (nerve D).Edge (c.hom.app (op ⦋0⦌) (v, a)) (c.hom.app (op ⦋0⦌) (v, b)) := by
    let f := lift (SSet.const v) (SSet.yonedaEquiv.symm e.edge : Δ[1] ⟶ coherentIso.{u})
    have ha : SSet.yonedaEquiv (stdSimplex.δ 1 ≫ f) = (v, a) := by
      have h : stdSimplex.δ 1 ≫ f = (SSet.const v : Δ[0] ⟶ _) ≫ endpoint _ a := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [f, SSet.comp_const]
        · simp only [Category.assoc, lift_snd, SSet.comp_const]
          exact e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero a)
      rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, endpoint_app]
    have hb : SSet.yonedaEquiv (stdSimplex.δ 0 ≫ f) = (v, b) := by
      have h : stdSimplex.δ 0 ≫ f = (SSet.const v : Δ[0] ⟶ _) ≫ endpoint _ b := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [f, SSet.comp_const]
        · simp only [Category.assoc, lift_snd, SSet.comp_const]
          exact e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero b)
      rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, endpoint_app]
    exact (SSet.Edge.mk (SSet.yonedaEquiv f)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ha])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hb])).map c.hom
  have h₀ : c.hom.app (op ⦋0⦌) (v, coherentIso.x₀) = mul.app (op ⦋0⦌) v := by
    rw [← endpoint_app, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, c.source]
  have h₁ : c.hom.app (op ⦋0⦌) (v, coherentIso.x₁) =
      ((β_ (nerve D) (nerve D)).hom ≫ mul).app (op ⦋0⦌) v := by
    rw [← endpoint_app, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, c.target]
  rw [← h₀, ← h₁]
  apply nerveEquiv.injective
  exact le_antisymm (leOfHom (nerve.homEquiv (path coherentIso.hom)))
    (leOfHom (nerve.homEquiv (path coherentIso.inv)))

/-- The coherent Cartesian comparison suffices for the symmetric adjunction
in a poset nerve. -/
theorem ProductAdjointFamily.symmetricAdjunction_poset {D : Type u} [PartialOrder D]
    {mul : nerve D ⊗ nerve D ⟶ nerve D} (F : ProductAdjointFamily mul)
    (x : (nerve D) _⦋0⦌) (c : CartesianProductInterchange mul) :
    IsQuasicategoryLeftAdjoint (opFunctorCompOpFunctorIso.inv.app (nerve D) ≫
      opFunctor.map (F.exponential x)) (F.exponential x) := by
  apply F.posetExponentialAdjunction x
  intro y z
  have h := interchange_at_posetVertex c (y, z)
  change _ = mul.app (op ⦋0⦌) (((β_ (nerve D) (nerve D)).hom).app (op ⦋0⦌) (y, z)) at h
  have hSwap : ((β_ (nerve D) (nerve D)).hom).app (op ⦋0⦌) (y, z) = (z, y) := by
    apply Prod.ext
    · exact congrArg (fun (f : nerve D ⊗ nerve D ⟶ nerve D) ↦ f.app (op ⦋0⦌) (y, z))
        (braiding_hom_fst (nerve D) (nerve D))
    · exact congrArg (fun (f : nerve D ⊗ nerve D ⟶ nerve D) ↦ f.app (op ⦋0⦌) (y, z))
        (braiding_hom_snd (nerve D) (nerve D))
  rwa [hSwap] at h

/-- The selected exponential sends the literal opposite of the supplied
colimit cocone to a limit cone in a poset nerve. -/
theorem ProductAdjointFamily.isLimitDiagram_oppositeCocone_poset {D : Type u} [PartialOrder D]
    {mul : nerve D ⊗ nerve D ⟶ nerve D} (F : ProductAdjointFamily mul)
    (x : (nerve D) _⦋0⦌) (c : CartesianProductInterchange mul)
    {K : SSet.{u}} (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ nerve D)
    (hq : IsColimitDiagram q) : IsLimitDiagram (oppositeCoconeDiagram q ≫ F.exponential x) :=
  isLimitDiagram_exponential_of_isColimit q hq (F.exponential x) (F.symmetricAdjunction_poset x c)

end

end HigherToposTheory.WeakExponentialLimit
