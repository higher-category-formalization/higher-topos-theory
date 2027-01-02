module

public import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
public import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter3.MarkedPrisms
import HigherToposTheory.Chapter3.SimplicialCylinderPrismComparison
import HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.JoinExtensions
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Left Kan extensions along full subcategory inclusions

[HTT Proposition 4.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=305)
compares the mapping cylinder of a full inclusion with a full subcategory of the
product with the interval. The latter is the coCartesian correspondence of the
inclusion, so the categorical equivalence uses the existing mapping-simplex
comparison. Over a time-one object the strict zero-fiber link is the original
comma simplicial set. Its cone lifts by choosing the unique interval coordinate
that is zero on the base and one on the cone point.

For the reverse implication about the identity extension, the time-one
deformation acts by identities on the extended diagram at each vertex. This
identifies the diagram with the pullback from its time-one face, so the
pointwise condition transfers along the established equivalent-diagram
criterion. The converse for existence uses the transported comma colimits
and Lemma 4.3.2.13.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (simplicialJoinStdIso
  simplicialJoinInl_naturality simplicialJoinInr_naturality stdSimplex_hom_ext_on_vertices)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.FullInclusionKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev Interval := (Δ[1] : SSet.{u})
abbrev timeVertex (i : Fin 2) : Interval.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

variable {C D : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)

/-- Keep all time-one vertices and the prescribed time-zero vertices. -/
@[expose]
def mixedVertices : ObjectProperty (C ⊗ Interval.{u}).HomotopyCategory := fun x ↦
  (SSet.HomotopyCategory.objEquiv x).2 = timeVertex 1 ∨
    P (SSet.HomotopyCategory.mk (SSet.HomotopyCategory.objEquiv x).1)

/-- The intermediate full subcategory of the product with the interval. -/
abbrev mixed := (fullSubcategory (C ⊗ Interval.{u}) (mixedVertices P) : SSet.{u})

abbrev mixedInclusion := (fullSubcategory (C ⊗ Interval.{u}) (mixedVertices P)).ι

/-- The original full subcategory of the source. -/
abbrev source := (fullSubcategory C P : SSet.{u})

abbrev sourceInclusion := (fullSubcategory C P).ι

/-- Forget the time coordinate in the mixed product. -/
abbrev forgetTime : mixed P ⟶ C := mixedInclusion P ≫ fst C Interval.{u}

/-- The interval projection of the mixed product. -/
abbrev time : mixed P ⟶ Interval.{u} := mixedInclusion P ≫ snd C Interval.{u}

private theorem vertex_zero_ne_one : timeVertex 0 ≠ timeVertex 1 := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h)

private theorem vertex_eq_zero_or_one (t : Interval.{u} _⦋0⦌) :
    t = timeVertex 0 ∨ t = timeVertex 1 := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i <;> simp

/-- The actual prism of the inclusion into the full product subcategory. -/
def prism : source P ⊗ Interval.{u} ⟶ mixed P :=
  Subcomplex.lift (sourceInclusion P ▷ Interval.{u}) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    exact Or.inr ((mem_fullSubcategory_obj_zero P _).1 x.1.property))

@[simp, reassoc]
theorem prism_ι : prism P ≫ mixedInclusion P = sourceInclusion P ▷ Interval.{u} :=
  Subcomplex.lift_ι _ _

/-- Put the original ambient category at time one. -/
def targetIn : C ⟶ mixed P :=
  Subcomplex.lift (IntervalCorrespondence.intervalFace C 1) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    left
    change ((IntervalCorrespondence.intervalFace C 1).app _ x).2 = timeVertex 1
    have h := ConcreteCategory.congr_hom
      (congr_app (CartesianMonoidalCategory.lift_snd (𝟙 C)
        (SSet.const (X := C) (timeVertex 1))) (op ⦋0⦌)) x
    exact h.trans rfl)

@[simp, reassoc]
theorem targetIn_ι : targetIn P ≫ mixedInclusion P = IntervalCorrespondence.intervalFace C 1 :=
  Subcomplex.lift_ι _ _

/-- Put the full subcategory at time zero. -/
abbrev sourceIn : source P ⟶ mixed P := IntervalCorrespondence.intervalFace _ 0 ≫ prism P

@[simp, reassoc]
theorem prism_time : prism P ≫ time P = snd (source P) Interval.{u} := by
  rw [prism_ι_assoc, CartesianMonoidalCategory.whiskerRight_snd]

@[simp, reassoc]
theorem prism_forgetTime : prism P ≫ forgetTime P = fst (source P) Interval.{u} ≫ sourceInclusion P := by
  rw [prism_ι_assoc, CartesianMonoidalCategory.whiskerRight_fst]

@[simp, reassoc]
theorem targetIn_time : targetIn P ≫ time P = SSet.const (timeVertex 1) := by
  rw [targetIn_ι_assoc, CartesianMonoidalCategory.lift_snd]

@[simp, reassoc]
theorem targetIn_forgetTime : targetIn P ≫ forgetTime P = 𝟙 _ := by
  rw [targetIn_ι_assoc, CartesianMonoidalCategory.lift_fst]

@[simp, reassoc]
theorem sourceIn_time : sourceIn P ≫ time P = SSet.const (timeVertex 0) := by
  rw [Category.assoc, prism_time, CartesianMonoidalCategory.lift_snd]

@[simp, reassoc]
theorem sourceIn_forgetTime : sourceIn P ≫ forgetTime P = sourceInclusion P := by
  rw [Category.assoc, prism_forgetTime, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

@[reassoc]
theorem prism_at_one :
    IntervalCorrespondence.intervalFace (source P) 1 ≫ prism P = sourceInclusion P ≫ targetIn P := by
  apply (cancel_mono (mixedInclusion P)).1
  rw [Category.assoc, prism_ι, Category.assoc, targetIn_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.comp_const]

private theorem const_of_point (x : (Δ[0] : SSet.{u}) ⟶ C) :
    SSet.const (SSet.yonedaEquiv x) = x := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private theorem fiberTime (i : Fin 2) :
    pullback.fst (time P) (SSet.const (X := Δ[0]) (timeVertex i)) ≫ time P =
      SSet.const (timeVertex i) := by
  rw [pullback.condition, SSet.comp_const]

private theorem fiber₀_forgetTime_range :
    Subcomplex.range
        (pullback.fst (time P) (SSet.const (X := Δ[0]) (timeVertex 0)) ≫ forgetTime P) ≤
      fullSubcategory C P := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  let q := (pullback.fst (time P) (SSet.const (X := Δ[0]) (timeVertex 0))).app (op ⦋0⦌) x
  have hqtime : q.val.2 = timeVertex 0 := by
    have h := ConcreteCategory.congr_hom
      (congr_app (fiberTime P 0) (op ⦋0⦌)) x
    change q.val.2 = (SSet.const (timeVertex 0)).app _ x at h
    exact h.trans rfl
  have hq := (mem_fullSubcategory_obj_zero (mixedVertices P) q.val).1 q.property
  change q.val.2 = timeVertex 1 ∨ P (SSet.HomotopyCategory.mk q.val.1) at hq
  change P (SSet.HomotopyCategory.mk q.val.1)
  exact hq.resolve_left (fun h ↦ vertex_zero_ne_one (hqtime.symm.trans h))

/-- The strict zero fiber of the mixed product is the original full subcategory. -/
def sourceFiberIso : source P ≅ correspondenceFiber (time P) 0 where
  hom := pullback.lift (sourceIn P) (stdSimplex.isTerminalObj₀.from _)
    (by rw [sourceIn_time, SSet.comp_const])
  inv := Subcomplex.lift _ (fiber₀_forgetTime_range P)
  hom_inv_id := by
    apply (cancel_mono (sourceInclusion P)).1
    rw [Category.assoc, Subcomplex.lift_ι, pullback.lift_fst_assoc, sourceIn_forgetTime,
      Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (cancel_mono (mixedInclusion P)).1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, sourceIn_forgetTime, Subcomplex.lift_ι]
        rfl
      · rw [Category.assoc, Category.assoc, sourceIn_time, SSet.comp_const]
        exact (fiberTime P 0).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The strict one fiber of the mixed product is the original ambient simplicial set. -/
def targetFiberIso : C ≅ correspondenceFiber (time P) 1 where
  hom := pullback.lift (targetIn P) (stdSimplex.isTerminalObj₀.from _)
    (by rw [targetIn_time, SSet.comp_const])
  inv := pullback.fst _ _ ≫ forgetTime P
  hom_inv_id := by rw [pullback.lift_fst_assoc, targetIn_forgetTime]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (cancel_mono (mixedInclusion P)).1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, targetIn_forgetTime, Category.comp_id]
        rfl
      · rw [Category.assoc, Category.assoc, targetIn_time, SSet.comp_const]
        exact (fiberTime P 1).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem mixedEdge_restrict [C.Quasicategory] {e : Interval.{u} ⟶ mixed P}
    (he : LeanFormalizations.Quasicategories.IsCocartesianEdge (snd C Interval.{u})
      (e ≫ mixedInclusion P)) :
    LeanFormalizations.Quasicategories.IsCocartesianEdge (time P) e := by
  rw [LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn] at he ⊢
  intro n d c sq hedge
  let over : CommSq (d ≫ mixedInclusion P) (horn (0 + n + 2) 0).ι
      (snd C Interval.{u}) c := ⟨by rw [Category.assoc]; exact sq.w⟩
  have hEdge : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫
      d ≫ mixedInclusion P = e ≫ mixedInclusion P := by rw [← Category.assoc, hedge]
  obtain ⟨l⟩ := (he n over hEdge).exists_lift
  have hRange : Subcomplex.range l.l ≤ fullSubcategory _ (mixedVertices P) := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let w : (Λ[0 + n + 2, 0] : SSet.{u}) _⦋0⦌ := ⟨x, by
      rw [SSet.horn_obj_eq_univ 0 0 (by omega)]
      trivial⟩
    have hx : (d.app (op ⦋0⦌) w).val = l.l.app (op ⦋0⦌) x :=
      by
        have h := ConcreteCategory.congr_hom (congr_app l.fac_left (op ⦋0⦌)) w
        change l.l.app (op ⦋0⦌) x = (d.app (op ⦋0⦌) w).val at h
        exact h.symm
    exact hx ▸ (mem_fullSubcategory_obj_zero (mixedVertices P) _).1
      (d.app (op ⦋0⦌) w).property
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hRange, ?_, ?_⟩
  · apply (cancel_mono (mixedInclusion P)).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact l.fac_left
  · change Subcomplex.lift l.l hRange ≫ mixedInclusion P ≫ snd C Interval.{u} = c
    rw [Subcomplex.lift_ι_assoc]
    exact l.fac_right

private theorem productPullback :
    IsPullback (fst C Interval.{u}) (snd C Interval.{u})
      (terminal.from C) (terminal.from Interval.{u}) :=
  IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _) terminalIsTerminal

private theorem verticalEdgeCocartesian [C.Quasicategory] (x : C _⦋0⦌)
    (b : Interval.{u} ⟶ Interval.{u}) :
    LeanFormalizations.Quasicategories.IsCocartesianEdge (snd C Interval.{u})
      (lift (SSet.const x) b) := by
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback
    (productPullback (C := C))
  rw [CartesianMonoidalCategory.lift_fst]
  let : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  let : Quasicategory (⊤_ SSet.{u}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _

private theorem initial_edge_vertex (b : Interval.{u} ⟶ Interval.{u})
    (w : Interval.{u} _⦋0⦌) (h : b.app (op ⦋0⦌) w = timeVertex 0) :
    b.app (op ⦋0⦌) (timeVertex 0) = timeVertex 0 := by
  let f := stdSimplex.fullyFaithful.preimage b
  have hf : stdSimplex.map f = b := stdSimplex.fullyFaithful.map_preimage b
  rw [← hf] at h ⊢
  apply stdSimplex.obj₀Equiv.injective
  change f.toOrderHom 0 = 0
  have h' := congrArg stdSimplex.obj₀Equiv h
  change f.toOrderHom (stdSimplex.obj₀Equiv w) = 0 at h'
  exact le_antisymm ((f.toOrderHom.monotone (Fin.zero_le _)).trans_eq h') (Fin.zero_le _)

private theorem mixedQuasicategory [C.Quasicategory] : (mixed P).Quasicategory := by
  let : Interval.{u}.Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration (snd C Interval.{u}) := ⟨innerFibrations.of_isPullback
    (productPullback (C := C)) ((quasicategory_iff_innerFibration C).1 inferInstance).mem⟩
  let : (C ⊗ Interval.{u}).Quasicategory := quasicategory_of_innerFibration (snd C Interval.{u})
  exact quasicategory_fullSubcategory (mixedVertices P)

private theorem time_isInnerFibration [C.Quasicategory] : InnerFibration (time P) :=
  (innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{u} 1) (time P)).2
    (mixedQuasicategory P)

/-- The interval projection is coCartesian, with the constant ambient-coordinate lifts. -/
theorem isCocartesianFibration_time [C.Quasicategory] : IsCocartesianFibration (time P) := by
  apply (isCocartesianFibration_iff_shared _).2
  refine ⟨(time_isInnerFibration P).mem, fun a b ha ↦ ?_⟩
  let x := SSet.yonedaEquiv a
  let f := lift (SSet.const x.val.1) b
  have hx : x.val.2 = b.app (op ⦋0⦌) (timeVertex 0) := by
    have h := congrArg SSet.yonedaEquiv ha
    simp only [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const] at h
    exact h
  have hr : Subcomplex.range f ≤ fullSubcategory _ (mixedVertices P) := by
    apply range_le_fullSubcategory_of_vertices
    intro w
    change (f.app (op ⦋0⦌) w).2 = timeVertex 1 ∨
      P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) w).1)
    have hf₀ : (f.app (op ⦋0⦌) w).1 = x.val.1 := by
      have h := ConcreteCategory.congr_hom (congr_app
        (CartesianMonoidalCategory.lift_fst (SSet.const x.val.1) b) (op ⦋0⦌)) w
      change (f.app (op ⦋0⦌) w).1 = C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x.val.1 at h
      rw [SimplexCategory.const_eq_id, op_id, C.map_id] at h
      exact h
    have hf₁ : (f.app (op ⦋0⦌) w).2 = b.app (op ⦋0⦌) w := by
      have h := ConcreteCategory.congr_hom (congr_app
        (CartesianMonoidalCategory.lift_snd (SSet.const x.val.1) b) (op ⦋0⦌)) w
      change (f.app (op ⦋0⦌) w).2 = _ at h
      exact h
    rw [hf₀, hf₁]
    rcases vertex_eq_zero_or_one (b.app (op ⦋0⦌) w) with h | h
    · right
      have hx0 := hx.trans (initial_edge_vertex b w h)
      have hP := (mem_fullSubcategory_obj_zero (mixedVertices P) x.val).1 x.property
      change x.val.2 = timeVertex 1 ∨ P (SSet.HomotopyCategory.mk x.val.1) at hP
      exact hP.resolve_left (fun h1 ↦ vertex_zero_ne_one (hx0.symm.trans h1))
    · exact Or.inl h
  let e := Subcomplex.lift f hr
  refine ⟨e, ?_, ?_, mixedEdge_restrict P ?_⟩
  · apply (cancel_mono (mixedInclusion P)).1
    rw [Category.assoc, Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      exact (const_of_point (a ≫ forgetTime P)).trans (by rfl)
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
      exact ha.symm
  · change e ≫ mixedInclusion P ≫ snd C Interval.{u} = b
    rw [Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_snd]
  · rw [Subcomplex.lift_ι]
    exact verticalEdgeCocartesian _ _

/-- The mixed product has the given full inclusion as its coCartesian transition. -/
@[expose]
def mixedCorrespondence : IntervalCorrespondence (source P) C where
  total := mixed P
  projection := time P
  source := (sourceFiberIso P).hom
  target := (targetFiberIso P).hom
  sourceEquivalence := categoricalEquivalences.of_isIso _
  targetEquivalence := categoricalEquivalences.of_isIso _

@[simp, reassoc]
theorem mixedCorrespondence_source : (mixedCorrespondence P).sourceInclusion = sourceIn P :=
  pullback.lift_fst _ _ _

@[simp, reassoc]
theorem mixedCorrespondence_target : (mixedCorrespondence P).targetInclusion = targetIn P :=
  pullback.lift_fst _ _ _

/-- The cylinder defining the transition is the prism on the original full subcategory. -/
def transitionCylinder :
    (mixedCorrespondence P).Cylinder (mixedCorrespondence P).sourceInclusion
      (sourceInclusion P ≫ (mixedCorrespondence P).targetInclusion) where
  hom := prism P
  over := prism_time P
  atSource := (mixedCorrespondence_source P).symm
  atTarget := (prism_at_one P).trans (by rw [mixedCorrespondence_target])

private theorem transition_edge_isCocartesian [C.Quasicategory] (x : (source P) _⦋0⦌) :
    IsCocartesianEdge (time P) (IntervalCorrespondence.intervalEdge x ≫ prism P) := by
  apply (isCocartesianEdge_iff_shared _ _).2 (mixedEdge_restrict P ?_)
  rw [Category.assoc, prism_ι]
  have h : IntervalCorrespondence.intervalEdge x ≫ (sourceInclusion P ▷ Interval.{u}) =
      lift (SSet.const x.val) (𝟙 Interval.{u}) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  rw [h]
  exact verticalEdgeCocartesian _ _

private theorem intervalFace_eq_ι₁ (X : SSet.{u}) :
    IntervalCorrespondence.intervalFace X 1 = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The actual map of the time-one cylinder into the mixed full subcategory. -/
def cylinderIn : LeftExtensionCylinder (sourceInclusion P) ⟶ mixed P :=
  pushout.desc (prism P) (targetIn P) (by rw [← intervalFace_eq_ι₁, prism_at_one])

@[simp, reassoc]
theorem prismIn_cylinderIn :
    LeftExtensionCylinder.prismIn (sourceInclusion P) ≫ cylinderIn P = prism P :=
  pushout.inl_desc _ _ _

@[simp, reassoc]
theorem targetIn_cylinderIn :
    LeftExtensionCylinder.targetIn (sourceInclusion P) ≫ cylinderIn P = targetIn P :=
  pushout.inr_desc _ _ _

@[simp, reassoc]
theorem sourceIn_cylinderIn :
    LeftExtensionCylinder.sourceIn (sourceInclusion P) ≫ cylinderIn P = sourceIn P := by
  rw [LeftExtensionCylinder.sourceIn, Category.assoc, prismIn_cylinderIn]
  apply (cancel_mono (mixedInclusion P)).1
  rw [Category.assoc, prism_ι, Category.assoc, prism_ι]
  apply CartesianMonoidalCategory.hom_ext <;> simp

@[simp, reassoc]
theorem cylinderIn_time : cylinderIn P ≫ time P =
    LeftExtensionCylinder.projection (sourceInclusion P) := by
  apply (LeftExtensionCylinder.isPushout _).hom_ext
  · rw [prismIn_cylinderIn_assoc, prism_time, LeftExtensionCylinder.prismIn_projection]
  · rw [targetIn_cylinderIn_assoc, targetIn_time, LeftExtensionCylinder.targetIn_projection]

/-- Comparison with the actual union of the prism and the time-one face. -/
theorem mono_cylinderIn : Mono (cylinderIn P) := by
  let A := fullSubcategory C P
  let po := SimplicialCylinderPrismComparison.isPushout_terminalPrism A
  let e := (LeftExtensionCylinder.isPushout A.ι).isoIsPushout _ _ po.flip
  let U := A.unionProd terminalEndpoint
  have h : cylinderIn P ≫ mixedInclusion P = e.hom ≫ U.ι := by
    apply (LeftExtensionCylinder.isPushout A.ι).hom_ext
    · rw [prismIn_cylinderIn_assoc, prism_ι, ← Category.assoc,
        IsPushout.inl_isoIsPushout_hom _ _ (LeftExtensionCylinder.isPushout A.ι) po.flip,
        Subcomplex.unionProd.ι₂_ι]
    · rw [targetIn_cylinderIn_assoc, targetIn_ι, ← Category.assoc,
        IsPushout.inr_isoIsPushout_hom _ _ (LeftExtensionCylinder.isPushout A.ι) po.flip,
        SimplicialCylinderPrismComparison.terminalIn_ι, intervalFace_eq_ι₁]
  have : Mono (cylinderIn P ≫ mixedInclusion P) := h.symm ▸
    (inferInstance : Mono (e.hom ≫ U.ι))
  exact mono_of_mono (cylinderIn P) (mixedInclusion P)

/-- The map into the mixed product is a categorical equivalence with the literal
prism and terminal legs. -/
theorem categoricalEquivalences_cylinderIn [C.Quasicategory] :
    categoricalEquivalences (cylinderIn P) := by
  obtain ⟨g, hg, _, hp, ht⟩ := (mixedCorrespondence P).exists_categoricalCylinderComparison
    (isCocartesianFibration_time P) (transitionCylinder P) (transition_edge_isCocartesian P)
  have h : g = cylinderIn P := by
    apply (LeftExtensionCylinder.isPushout (sourceInclusion P)).hom_ext
    · exact hp.trans (prismIn_cylinderIn P).symm
    · exact ht.trans ((mixedCorrespondence_target P).trans (targetIn_cylinderIn P).symm)
  exact h ▸ hg

private abbrev Point := (Δ[0] : SSet.{u})

/-- The time coordinate of a comma cone at a time-one vertex. -/
private def coneTime (T : SSet.{u}) : simplicialJoin T Point.{u} ⟶ Interval.{u} :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from T ×ₘ 𝟙 Point.{u}) ≫
    (simplicialJoinStdIso 0 0).hom

@[simp, reassoc]
private theorem coneTime_inl (T : SSet.{u}) :
    simplicialJoinInl T Point.{u} ≫ coneTime T = SSet.const (timeVertex 0) := by
  rw [coneTime, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  rw [simplicialJoinStdIso_inl]
  have h : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
    ext i
    fin_cases i
    rfl
  rw [h]
  change stdSimplex.isTerminalObj₀.from T ≫ stdSimplex.δ (1 : Fin 2) = _
  rw [stdSimplex.δ_one_eq_const, SSet.comp_const]

@[simp, reassoc]
private theorem coneTime_inr (T : SSet.{u}) :
    simplicialJoinInr T Point.{u} ≫ coneTime T = SSet.const (timeVertex 1) := by
  rw [coneTime, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  rw [simplicialJoinStdIso_inr]
  have h : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
    ext i
    fin_cases i
    rfl
  rw [h]
  exact stdSimplex.δ_zero_eq_const

private theorem coneTime_unique {T : SSet.{u}} (b : simplicialJoin T Point.{u} ⟶ Interval.{u})
    (h₀ : simplicialJoinInl T Point.{u} ≫ b = SSet.const (timeVertex 0))
    (h₁ : simplicialJoinInr T Point.{u} ≫ b = SSet.const (timeVertex 1)) :
    b = coneTime T := by
  apply stdSimplex_hom_ext_on_vertices
  intro x
  rcases simplicialJoin_vertex_mem_range T Point.{u} x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (congr_app (h₀.trans (coneTime_inl T).symm) _) y
  · exact ConcreteCategory.congr_hom (congr_app (h₁.trans (coneTime_inr T).symm) _) y

private def linkMapFromCone {A B T S : SSet.{u}} {i : A ⟶ B} {σ : S ⟶ B}
    (a : T ⟶ A) (c : simplicialJoin T S ⟶ B)
    (ha : simplicialJoinInl T S ≫ c = a ≫ i) (hc : simplicialJoinInr T S ≫ c = σ) :
    T ⟶ relativeLink i σ :=
  pullback.lift ((simplicialOvercategoryHomEquiv σ T).symm ⟨c, hc⟩) a (by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact ha)

@[simp, reassoc]
private theorem linkMapFromCone_projection {A B T S : SSet.{u}} {i : A ⟶ B} {σ : S ⟶ B}
    (a : T ⟶ A) (c : simplicialJoin T S ⟶ B)
    (ha : simplicialJoinInl T S ≫ c = a ≫ i) (hc : simplicialJoinInr T S ≫ c = σ) :
    linkMapFromCone a c ha hc ≫ linkProjection i σ = a :=
  pullback.lift_snd _ _ _

@[reassoc]
private theorem linkMapFromCone_evaluation {A B T S : SSet.{u}} {i : A ⟶ B} {σ : S ⟶ B}
    (a : T ⟶ A) (c : simplicialJoin T S ⟶ B)
    (ha : simplicialJoinInl T S ≫ c = a ≫ i) (hc : simplicialJoinInr T S ≫ c = σ) :
    simplicialJoinBifunctor.map (linkMapFromCone a c ha hc ×ₘ 𝟙 S) ≫ linkEvaluation i σ = c := by
  rw [linkEvaluation_on_probe, linkMapFromCone, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem linkMap_ext {A B T S : SSet.{u}} {i : A ⟶ B} {σ : S ⟶ B}
    {a b : T ⟶ relativeLink i σ}
    (h₀ : a ≫ linkProjection i σ = b ≫ linkProjection i σ)
    (h₁ : simplicialJoinBifunctor.map (a ×ₘ 𝟙 S) ≫ linkEvaluation i σ =
      simplicialJoinBifunctor.map (b ×ₘ 𝟙 S) ≫ linkEvaluation i σ) : a = b := by
  apply pullback.hom_ext _ h₀
  apply (simplicialOvercategoryHomEquiv σ T).injective
  apply Subtype.ext
  simpa only [linkEvaluation_on_probe] using h₁

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition with a full-subcategory inclusion gives an isomorphism of the actual links.
This proof is adapted from Book pull request #977 by ochachacha, and is used in the
fixed-ambient Ind and full-subcategory cocompletion comparisons. -/
theorem isIso_linkPostcomp_fullSubcategory {A B S : SSet.{u}}
    (P : ObjectProperty B.HomotopyCategory) {i : A ⟶ (fullSubcategory B P : SSet.{u})}
    {σ : S ⟶ (fullSubcategory B P : SSet.{u})} {i' : A ⟶ B} {τ : S ⟶ B}
    (w : i ≫ (fullSubcategory B P).ι = 𝟙 A ≫ i') (h : σ ≫ (fullSubcategory B P).ι = τ) :
    IsIso (linkPostcomp w h) := by
  have hi : i ≫ (fullSubcategory B P).ι = i' := w.trans (Category.id_comp _)
  subst i'
  subst τ
  let I := (fullSubcategory B P).ι
  let m := linkPostcomp (g₀ := 𝟙 A) (Category.id_comp (i ≫ I)).symm
    (rfl : σ ≫ I = _)
  let c := linkEvaluation (i ≫ I) (σ ≫ I)
  let j := linkProjection (i ≫ I) (σ ≫ I)
  have hr : Subcomplex.range c ≤ fullSubcategory B P := by
    apply simplicialJoin_range_le_fullSubcategory P c
    · rw [linkEvaluation_inl]
      rintro d _ ⟨x, rfl⟩
      exact (i.app d (j.app d x)).property
    · rw [linkEvaluation_inr]
      rintro d _ ⟨x, rfl⟩
      exact (σ.app d x).property
  let l := Subcomplex.lift c hr
  have h₀ : simplicialJoinInl _ _ ≫ l = j ≫ i := by
    apply (cancel_mono I).1
    rw [Category.assoc, Subcomplex.lift_ι, linkEvaluation_inl, Category.assoc]
  have h₁ : simplicialJoinInr _ _ ≫ l = σ := by
    apply (cancel_mono I).1
    rw [Category.assoc, Subcomplex.lift_ι, linkEvaluation_inr]
  let n := FullInclusionKanExtension.linkMapFromCone j l h₀ h₁
  have hm₀ : m ≫ j = linkProjection i σ := (linkPostcomp_projection _ _).trans (Category.comp_id _)
  have hm₁ : simplicialJoinBifunctor.map (m ×ₘ 𝟙 S) ≫ c = linkEvaluation i σ ≫ I :=
    linkPostcomp_evaluation _ _
  have hn₀ : n ≫ linkProjection i σ = j := FullInclusionKanExtension.linkMapFromCone_projection ..
  have hn₁ : simplicialJoinBifunctor.map (n ×ₘ 𝟙 S) ≫ linkEvaluation i σ = l :=
    FullInclusionKanExtension.linkMapFromCone_evaluation ..
  refine ⟨⟨n, FullInclusionKanExtension.linkMap_ext ?_ ?_, FullInclusionKanExtension.linkMap_ext ?_ ?_⟩⟩
  · rw [Category.assoc, hn₀, hm₀, Category.id_comp]
  · apply (cancel_mono I).1
    have hmn : (m ≫ n) ×ₘ 𝟙 S = (m ×ₘ 𝟙 S) ≫ (n ×ₘ 𝟙 S) := by
      rw [prod_comp, Category.comp_id]
    change (simplicialJoinBifunctor.map ((m ≫ n) ×ₘ 𝟙 S) ≫ linkEvaluation i σ) ≫ I = _
    rw [hmn, CategoryTheory.Functor.map_comp]
    calc
      _ = simplicialJoinBifunctor.map (m ×ₘ 𝟙 S) ≫
          (simplicialJoinBifunctor.map (n ×ₘ 𝟙 S) ≫ linkEvaluation i σ) ≫ I := by
        simp only [Category.assoc]
      _ = linkEvaluation i σ ≫ I := by rw [hn₁, Subcomplex.lift_ι, hm₁]
      _ = _ := by rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [Category.assoc, hm₀, hn₀, Category.id_comp]
  · have hnm : (n ≫ m) ×ₘ 𝟙 S = (n ×ₘ 𝟙 S) ≫ (m ×ₘ 𝟙 S) := by
      rw [prod_comp, Category.comp_id]
    change simplicialJoinBifunctor.map ((n ≫ m) ×ₘ 𝟙 S) ≫ c = _
    rw [hnm, Functor.map_comp, Category.assoc, hm₁, ← Category.assoc,
      hn₁, Subcomplex.lift_ι, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

private abbrev ambientPoint (x : C _⦋0⦌) : Point.{u} ⟶ C := SSet.yonedaEquiv.symm x
private abbrev mixedPoint (x : C _⦋0⦌) : Point.{u} ⟶ mixed P :=
  ambientPoint x ≫ targetIn P

private abbrev ambientLink (x : C _⦋0⦌) :=
  relativeLink (sourceInclusion P) (ambientPoint x)

private abbrev mixedLink (x : C _⦋0⦌) :=
  relativeLink (sourceIn P) (mixedPoint P x)

private def linkToAmbient (x : C _⦋0⦌) : mixedLink P x ⟶ ambientLink P x :=
  linkPostcomp (g := forgetTime P) (g₀ := 𝟙 _) (sourceIn_forgetTime P |>.trans
    (Category.id_comp _).symm) (by
      change (ambientPoint x ≫ targetIn P) ≫ forgetTime P = ambientPoint x
      rw [Category.assoc, targetIn_forgetTime, Category.comp_id])

@[simp, reassoc]
private theorem linkToAmbient_projection (x : C _⦋0⦌) :
    linkToAmbient P x ≫ linkProjection _ _ = linkProjection (sourceIn P) (mixedPoint P x) := by
  simp [linkToAmbient]

@[reassoc]
private theorem linkToAmbient_evaluation (x : C _⦋0⦌) :
    simplicialJoinBifunctor.map (linkToAmbient P x ×ₘ 𝟙 Point.{u}) ≫
      linkEvaluation (sourceInclusion P) (ambientPoint x) =
    linkEvaluation (sourceIn P) (mixedPoint P x) ≫ forgetTime P :=
  linkPostcomp_evaluation _ _

private theorem mixedLinkEvaluation_time (x : C _⦋0⦌) :
    linkEvaluation (sourceIn P) (mixedPoint P x) ≫ time P = coneTime (mixedLink P x) := by
  apply coneTime_unique
  · rw [linkEvaluation_inl_assoc, sourceIn_time, SSet.comp_const]
  · rw [linkEvaluation_inr_assoc, Category.assoc, targetIn_time, SSet.comp_const]

private def ambientConeIntoProduct (x : C _⦋0⦌) :
    simplicialJoin (ambientLink P x) Point.{u} ⟶ C ⊗ Interval.{u} :=
  lift (linkEvaluation (sourceInclusion P) (ambientPoint x)) (coneTime (ambientLink P x))

private theorem ambientConeIntoProduct_inl (x : C _⦋0⦌) :
    simplicialJoinInl _ _ ≫ ambientConeIntoProduct P x =
      linkProjection (sourceInclusion P) (ambientPoint x) ≫ sourceIn P ≫ mixedInclusion P := by
  apply CartesianMonoidalCategory.hom_ext
  · change (simplicialJoinInl _ _ ≫ ambientConeIntoProduct P x) ≫ fst _ _ =
      linkProjection _ _ ≫ sourceIn P ≫ forgetTime P
    rw [Category.assoc, ambientConeIntoProduct, CartesianMonoidalCategory.lift_fst,
      linkEvaluation_inl, sourceIn_forgetTime]
  · change (simplicialJoinInl _ _ ≫ ambientConeIntoProduct P x) ≫ snd _ _ =
      linkProjection _ _ ≫ sourceIn P ≫ time P
    rw [Category.assoc, ambientConeIntoProduct, CartesianMonoidalCategory.lift_snd,
      coneTime_inl, sourceIn_time, SSet.comp_const]

private theorem ambientConeIntoProduct_inr (x : C _⦋0⦌) :
    simplicialJoinInr _ _ ≫ ambientConeIntoProduct P x =
      mixedPoint P x ≫ mixedInclusion P := by
  apply CartesianMonoidalCategory.hom_ext
  · change (simplicialJoinInr _ _ ≫ ambientConeIntoProduct P x) ≫ fst _ _ =
      ambientPoint x ≫ targetIn P ≫ forgetTime P
    rw [Category.assoc, ambientConeIntoProduct, CartesianMonoidalCategory.lift_fst,
      linkEvaluation_inr, targetIn_forgetTime, Category.comp_id]
  · change (simplicialJoinInr _ _ ≫ ambientConeIntoProduct P x) ≫ snd _ _ =
      ambientPoint x ≫ targetIn P ≫ time P
    rw [Category.assoc, ambientConeIntoProduct, CartesianMonoidalCategory.lift_snd,
      coneTime_inr, targetIn_time, SSet.comp_const]

private def ambientConeIntoMixed (x : C _⦋0⦌) : simplicialJoin (ambientLink P x) Point.{u} ⟶ mixed P :=
  Subcomplex.lift (ambientConeIntoProduct P x) (by
    apply simplicialJoin_range_le_fullSubcategory
    · rw [ambientConeIntoProduct_inl, ← Category.assoc]
      rintro d y ⟨z, rfl⟩
      exact (((linkProjection (sourceInclusion P) (ambientPoint x) ≫ sourceIn P).app d) z).property
    · rw [ambientConeIntoProduct_inr]
      rintro d y ⟨z, rfl⟩
      exact ((mixedPoint P x).app d z).property)

@[simp, reassoc]
private theorem ambientConeIntoMixed_inl (x : C _⦋0⦌) :
    simplicialJoinInl _ _ ≫ ambientConeIntoMixed P x =
      linkProjection (sourceInclusion P) (ambientPoint x) ≫ sourceIn P := by
  apply (cancel_mono (mixedInclusion P)).1
  rw [Category.assoc, ambientConeIntoMixed, Subcomplex.lift_ι, ambientConeIntoProduct_inl]
  simp only [Category.assoc]

@[simp, reassoc]
private theorem ambientConeIntoMixed_inr (x : C _⦋0⦌) :
    simplicialJoinInr _ _ ≫ ambientConeIntoMixed P x = mixedPoint P x := by
  apply (cancel_mono (mixedInclusion P)).1
  rw [Category.assoc, ambientConeIntoMixed, Subcomplex.lift_ι, ambientConeIntoProduct_inr]

@[simp, reassoc]
private theorem ambientConeIntoMixed_forgetTime (x : C _⦋0⦌) :
    ambientConeIntoMixed P x ≫ forgetTime P = linkEvaluation (sourceInclusion P) (ambientPoint x) := by
  change ambientConeIntoMixed P x ≫ mixedInclusion P ≫ fst _ _ = _
  rw [ambientConeIntoMixed, Subcomplex.lift_ι_assoc, ambientConeIntoProduct, CartesianMonoidalCategory.lift_fst]

private def linkToMixed (x : C _⦋0⦌) : ambientLink P x ⟶ mixedLink P x :=
  linkMapFromCone (linkProjection _ _) (ambientConeIntoMixed P x)
    (ambientConeIntoMixed_inl P x) (ambientConeIntoMixed_inr P x)

@[simp, reassoc]
private theorem linkToMixed_projection (x : C _⦋0⦌) :
    linkToMixed P x ≫ linkProjection (sourceIn P) (mixedPoint P x) =
      linkProjection (sourceInclusion P) (ambientPoint x) :=
  linkMapFromCone_projection _ _ _ _

@[reassoc]
private theorem linkToMixed_evaluation (x : C _⦋0⦌) :
    simplicialJoinBifunctor.map (linkToMixed P x ×ₘ 𝟙 Point.{u}) ≫
      linkEvaluation (sourceIn P) (mixedPoint P x) =
    ambientConeIntoMixed P x :=
  linkMapFromCone_evaluation _ _ _ _

private theorem joinMap_comp {A B E : SSet.{u}} (a : A ⟶ B) (b : B ⟶ E) :
    simplicialJoinBifunctor.map ((a ≫ b) ×ₘ 𝟙 Point.{u}) =
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 Point.{u}) ≫
        simplicialJoinBifunctor.map (b ×ₘ 𝟙 Point.{u}) := by
  rw [← Functor.map_comp]
  rfl

private theorem joinMap_id (A : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 Point.{u}) = 𝟙 _ := by
  rw [← prod_id]
  exact simplicialJoinBifunctor.map_id _

/-- At time one the comma simplicial set of the time-zero row is canonically
the ordinary full-inclusion comma simplicial set. -/
private def mixedLinkIso (x : C _⦋0⦌) : mixedLink P x ≅ ambientLink P x where
  hom := linkToAmbient P x
  inv := linkToMixed P x
  hom_inv_id := by
    apply linkMap_ext
    · simp
    · rw [joinMap_comp, Category.assoc, linkToMixed_evaluation, joinMap_id, Category.id_comp]
      apply (cancel_mono (mixedInclusion P)).1
      apply CartesianMonoidalCategory.hom_ext
      · change simplicialJoinBifunctor.map (linkToAmbient P x ×ₘ 𝟙 Point.{u}) ≫
          ambientConeIntoMixed P x ≫ forgetTime P =
          linkEvaluation (sourceIn P) (mixedPoint P x) ≫ forgetTime P
        rw [ambientConeIntoMixed_forgetTime, linkToAmbient_evaluation]
      · change simplicialJoinBifunctor.map (linkToAmbient P x ×ₘ 𝟙 Point.{u}) ≫
          ambientConeIntoMixed P x ≫ time P =
          linkEvaluation (sourceIn P) (mixedPoint P x) ≫ time P
        rw [mixedLinkEvaluation_time]
        apply coneTime_unique
        · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
            ambientConeIntoMixed_inl_assoc]
          change linkToAmbient P x ≫ linkProjection (sourceInclusion P) (ambientPoint x) ≫
            sourceIn P ≫ time P = _
          rw [sourceIn_time, SSet.comp_const, SSet.comp_const]
        · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
            ambientConeIntoMixed_inr_assoc]
          rw [targetIn_time, SSet.comp_const]
  inv_hom_id := by
    apply linkMap_ext
    · simp
    · rw [joinMap_comp, Category.assoc, linkToAmbient_evaluation, linkToMixed_evaluation_assoc,
        ambientConeIntoMixed_forgetTime, joinMap_id, Category.id_comp]

@[simp, reassoc]
theorem sourceFiberIso_hom_inclusion :
    (sourceFiberIso P).hom ≫ LeftKanExtension.zeroFiberInclusion (time P) = sourceIn P :=
  pullback.lift_fst _ _ _

private abbrev pureVertex (x : C _⦋0⦌) : (mixed P) _⦋0⦌ := (targetIn P).app (op ⦋0⦌) x

private theorem mixedPoint_eq (x : C _⦋0⦌) :
    mixedPoint P x = SSet.yonedaEquiv.symm (pureVertex P x) := by
  rw [mixedPoint, ambientPoint, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, SSet.const_comp]

private def zeroFiberLinkIso (x : C _⦋0⦌) :
    relativeLink (LeftKanExtension.zeroFiberInclusion (time P)) (mixedPoint P x) ≅ mixedLink P x where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (sourceFiberIso P).inv) (by
    rw [Category.assoc, ← sourceFiberIso_hom_inclusion P,
      Iso.inv_hom_id_assoc, pullback.condition])
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (sourceFiberIso P).hom) (by
    rw [Category.assoc, sourceFiberIso_hom_inclusion, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

@[reassoc]
private theorem zeroFiberLinkIso_evaluation (x : C _⦋0⦌) :
    simplicialJoinBifunctor.map ((zeroFiberLinkIso P x).hom ×ₘ 𝟙 Point.{u}) ≫
        linkEvaluation (sourceIn P) (mixedPoint P x) =
      linkEvaluation (LeftKanExtension.zeroFiberInclusion (time P)) (mixedPoint P x) := by
  rw [linkEvaluation_on_probe, zeroFiberLinkIso, pullback.lift_fst]
  have h := linkEvaluation_on_probe (LeftKanExtension.zeroFiberInclusion (time P))
    (mixedPoint P x) (𝟙 _)
  rw [joinMap_id, Category.id_comp, Category.id_comp] at h
  exact h.symm

/-- The strict zero-fiber comma over a time-one object identifies with the
original comma simplicial set and its diagram projection. -/
private def strictTimeOneLinkIso (x : C _⦋0⦌) :
    relativeLink (LeftKanExtension.zeroFiberInclusion (time P)) (mixedPoint P x) ≅ ambientLink P x :=
  zeroFiberLinkIso P x ≪≫ mixedLinkIso P x

@[reassoc]
private theorem strictTimeOneLinkIso_evaluation (x : C _⦋0⦌) :
    simplicialJoinBifunctor.map ((strictTimeOneLinkIso P x).hom ×ₘ 𝟙 Point.{u}) ≫
        linkEvaluation (sourceInclusion P) (ambientPoint x) =
      linkEvaluation (LeftKanExtension.zeroFiberInclusion (time P)) (mixedPoint P x) ≫
        forgetTime P := by
  rw [strictTimeOneLinkIso, Iso.trans_hom, joinMap_comp, Category.assoc]
  change simplicialJoinBifunctor.map ((zeroFiberLinkIso P x).hom ×ₘ 𝟙 Point.{u}) ≫
      simplicialJoinBifunctor.map (linkToAmbient P x ×ₘ 𝟙 Point.{u}) ≫
        linkEvaluation (sourceInclusion P) (ambientPoint x) = _
  rw [linkToAmbient_evaluation, zeroFiberLinkIso_evaluation_assoc]

@[reassoc]
private theorem strictTimeOneLinkIso_inv_projection (x : C _⦋0⦌) :
    (strictTimeOneLinkIso P x).inv ≫
      linkProjection (LeftKanExtension.zeroFiberInclusion (time P)) (mixedPoint P x) ≫
        LeftKanExtension.zeroFiberInclusion (time P) =
      linkProjection (sourceInclusion P) (ambientPoint x) ≫ sourceIn P := by
  rw [strictTimeOneLinkIso, Iso.trans_inv, Category.assoc]
  change linkToMixed P x ≫ (zeroFiberLinkIso P x).inv ≫
    linkProjection (LeftKanExtension.zeroFiberInclusion (time P)) (mixedPoint P x) ≫
      LeftKanExtension.zeroFiberInclusion (time P) = _
  have h : (zeroFiberLinkIso P x).inv ≫
      linkProjection (LeftKanExtension.zeroFiberInclusion (time P)) (mixedPoint P x) =
    linkProjection (sourceIn P) (mixedPoint P x) ≫ (sourceFiberIso P).hom :=
    pullback.lift_snd _ _ _
  rw [reassoc_of% h, sourceFiberIso_hom_inclusion, linkToMixed_projection_assoc]

/-- The absolute pointwise left Kan condition along the original full subcategory. -/
@[expose]
def IsPointwiseLeftKan (f : C ⟶ D) : Prop :=
  ∀ x : C _⦋0⦌, IsColimitDiagram (inducedCommaCone P f x)

private theorem absolute_iff_relative {K : SSet.{u}} (q : simplicialJoin K Point.{u} ⟶ D) :
    PointwiseKanExtension.IsRelativeColimitDiagram (terminal.from D) q ↔ IsColimitDiagram q := by
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
    isRelativeColimitDiagram_terminal_iff]

private theorem included_mixed_colimit [C.Quasicategory] [D.Quasicategory]
    (G : mixed P ⟶ D) (x : (mixed P) _⦋0⦌) (h : x.val.2 = timeVertex 0) :
    IsColimitDiagram (LeftKanExtension.zeroFiberCone (time P) G x) := by
  let : (mixed P).Quasicategory := mixedQuasicategory P
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  let Q := LeftKanExtension.zeroVertices (time P)
  have hx : Q (vertexAt x 0) := by
    change (time P).app (op ⦋0⦌) ((mixed P).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) =
      timeVertex 0
    rw [SimplexCategory.const_eq_id, op_id, (mixed P).map_id]
    exact h
  have hc : IsColimitDiagram (inducedCommaCone Q G x) :=
    (absolute_iff_relative _).1
      (isRelativeColimitDiagram_inducedCommaCone_of_included (p := terminal.from D) G x hx)
  rw [← LeftKanExtension.zeroFiberCommaIso_evaluation]
  exact (isColimitDiagram_restrict_iff
    (isCofinal_of_isIso (LeftKanExtension.zeroFiberCommaIso (time P) x).hom)
    (inducedCommaCone Q G x)).1 hc

private theorem pureVertex_eq_of_timeOne (x : (mixed P) _⦋0⦌)
    (h : x.val.2 = timeVertex 1) : pureVertex P x.val.1 = x := by
  apply Subtype.ext
  apply Prod.ext
  · have h₀ := ConcreteCategory.congr_hom (congr_app (targetIn_forgetTime P) (op ⦋0⦌)) x.val.1
    exact h₀
  · have h₁ := ConcreteCategory.congr_hom (congr_app (targetIn_time P) (op ⦋0⦌)) x.val.1
    exact h₁.trans h.symm

/-- The pulled-back diagram on the mixed product is pointwise left Kan
from the strict zero fiber precisely when the original diagram is pointwise
left Kan along the full subcategory. -/
theorem isLeftKanFromZeroFiber_forgetTime_iff [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) :
    LeftKanExtension.IsLeftKanFromZeroFiber (time P) (forgetTime P ≫ f) ↔ IsPointwiseLeftKan P f := by
  have h (x : C _⦋0⦌) :
      IsColimitDiagram (LeftKanExtension.zeroFiberCone (time P) (forgetTime P ≫ f) (pureVertex P x)) ↔
      IsColimitDiagram (inducedCommaCone P f x) := by
    unfold LeftKanExtension.zeroFiberCone
    rw [← mixedPoint_eq, ← Category.assoc _ (forgetTime P) f, ← strictTimeOneLinkIso_evaluation P x,
      Category.assoc]
    change IsColimitDiagram (simplicialJoinBifunctor.map ((strictTimeOneLinkIso P x).hom ×ₘ 𝟙 Point.{u}) ≫
      linkEvaluation (sourceInclusion P) (ambientPoint x) ≫ f) ↔ _
    change _ ↔ IsColimitDiagram (linkEvaluation (sourceInclusion P) (SSet.yonedaEquiv.symm x) ≫ f)
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso (strictTimeOneLinkIso P x).hom) _).symm
  constructor
  · exact fun hF x ↦ (h x).1 (hF (pureVertex P x))
  · intro hF x
    rcases vertex_eq_zero_or_one x.val.2 with hx | hx
    · exact included_mixed_colimit P _ x hx
    · rw [← pureVertex_eq_of_timeOne P x hx]
      exact (h _).2 (hF _)

/-- The cylinder of the left extension with target `f` and the identity edge on
its restriction. -/
def identityExtensionCylinder (f : C ⟶ D) :
    LeftExtensionCylinder (sourceInclusion P) ⟶ D :=
  cylinderIn P ≫ forgetTime P ≫ f

@[simp, reassoc]
theorem prismIn_identityExtensionCylinder (f : C ⟶ D) :
    LeftExtensionCylinder.prismIn (sourceInclusion P) ≫ identityExtensionCylinder P f =
      fst (source P) Interval.{u} ≫ sourceInclusion P ≫ f := by
  rw [identityExtensionCylinder, prismIn_cylinderIn_assoc, ← Category.assoc, prism_forgetTime,
    Category.assoc]

@[simp, reassoc]
theorem targetIn_identityExtensionCylinder (f : C ⟶ D) :
    LeftExtensionCylinder.targetIn (sourceInclusion P) ≫ identityExtensionCylinder P f = f := by
  rw [identityExtensionCylinder, targetIn_cylinderIn_assoc, ← Category.assoc, targetIn_forgetTime,
    Category.id_comp]

private theorem identityExtensionCylinder_isLeftKan_of_pointwise [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : IsPointwiseLeftKan P f) :
    IsLeftKanExtensionAlong (identityExtensionCylinder P f) := by
  exact ⟨⟨mixed P, mixedQuasicategory P, time P, cylinderIn P, categoricalEquivalences_cylinderIn P,
    cylinderIn_time P, forgetTime P ≫ f, rfl, (isLeftKanFromZeroFiber_forgetTime_iff P f).2 hf⟩⟩

private def advanceInProduct : mixed P ⊗ Interval.{u} ⟶ C ⊗ Interval.{u} :=
  lift (fst _ _ ≫ forgetTime P)
    ((time P ▷ Interval.{u}) ≫ HornPrism.retraction MarkedSSet.maxFold)

private theorem advanceInProduct_first {d : SimplexCategoryᵒᵖ}
    (x : (mixed P).obj d) (s : Interval.{u}.obj d) :
    ((advanceInProduct P).app d (x, s)).1 = x.val.1 := rfl

private theorem advanceInProduct_second {n : ℕ} (x : (mixed P) _⦋n⦌)
    (s : Interval.{u} _⦋n⦌) (i : Fin (n + 1)) :
    ((advanceInProduct P).app (op ⦋n⦌) (x, s)).2 i = max (x.val.2 i) (s i) := rfl

/-- The cylinder that moves time-zero vertices to their time-one copies, fixes the
time-one vertices, and leaves the original coordinate unchanged. -/
private def advance : mixed P ⊗ Interval.{u} ⟶ mixed P :=
  Subcomplex.lift (advanceInProduct P) (by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨x, t⟩
    have hx := (mem_fullSubcategory_obj_zero (mixedVertices P) x.val).1 x.property
    change x.val.2 = timeVertex 1 ∨ P (SSet.HomotopyCategory.mk x.val.1) at hx
    change ((advanceInProduct P).app _ (x, t)).2 = timeVertex 1 ∨
      P (SSet.HomotopyCategory.mk ((advanceInProduct P).app _ (x, t)).1)
    rcases hx with h | h
    · left
      apply stdSimplex.ext
      intro i
      rw [advanceInProduct_second P x t i, h]
      change max 1 (t i) = 1
      exact max_eq_left (Fin.le_last _)
    · exact Or.inr ((advanceInProduct_first P x t).symm ▸ h))

@[simp, reassoc]
private theorem advance_inclusion : advance P ≫ mixedInclusion P = advanceInProduct P :=
  Subcomplex.lift_ι _ _

private theorem advance_ι₀ : SSet.ι₀ ≫ advance P = 𝟙 _ := by
  apply (cancel_mono (mixedInclusion P)).1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, advance_inclusion_assoc, advanceInProduct,
      Category.id_comp]
    rfl
  · simp only [Category.assoc, advance_inclusion_assoc, Category.id_comp]
    apply stdSimplex_hom_ext_on_vertices
    intro x
    apply stdSimplex.ext
    intro i
    change ((advanceInProduct P).app (op ⦋0⦌) (x, timeVertex 0)).2 i = x.val.2 i
    rw [advanceInProduct_second]
    change max (x.val.2 i) 0 = x.val.2 i
    exact max_eq_left (Fin.zero_le _)

private theorem advance_ι₁ : SSet.ι₁ ≫ advance P = forgetTime P ≫ targetIn P := by
  apply (cancel_mono (mixedInclusion P)).1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, advance_inclusion_assoc, advanceInProduct,
      SSet.ι₁_fst_assoc, targetIn_ι_assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
  · simp only [Category.assoc, advance_inclusion_assoc]
    apply stdSimplex_hom_ext_on_vertices
    intro x
    apply stdSimplex.ext
    intro i
    change ((advanceInProduct P).app (op ⦋0⦌) (x, timeVertex 1)).2 i =
      (forgetTime P ≫ targetIn P ≫ time P).app _ x i
    rw [targetIn_time, SSet.comp_const, advanceInProduct_second]
    change max (x.val.2 i) 1 = 1
    exact max_eq_right (Fin.le_last _)

private theorem intervalEdge_app_vertex {X : SSet.{u}} (x : X _⦋0⦌)
    (t : Interval.{u} _⦋0⦌) :
    (IntervalCorrespondence.intervalEdge x).app (op ⦋0⦌) t = (x, t) := by
  change (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x, t) = (x, t)
  rw [SimplexCategory.const_eq_id, op_id, X.map_id]
  rfl

private theorem advanceEdge_zero {x : (mixed P) _⦋0⦌} (hx : x.val.2 = timeVertex 0)
    {y : (source P) _⦋0⦌} (hy : y.val = x.val.1) :
    IntervalCorrespondence.intervalEdge x ≫ advance P =
      IntervalCorrespondence.intervalEdge y ≫ prism P := by
  apply (cancel_mono (mixedInclusion P)).1
  apply CartesianMonoidalCategory.hom_ext
  · change (IntervalCorrespondence.intervalEdge x ≫ advance P) ≫
      mixedInclusion P ≫ fst C Interval.{u} =
      (IntervalCorrespondence.intervalEdge y ≫ prism P) ≫ mixedInclusion P ≫ fst C Interval.{u}
    rw [Category.assoc, Category.assoc, advance_inclusion_assoc, advanceInProduct,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst_assoc,
      ← Category.assoc _ (mixedInclusion P), prism_forgetTime, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, SSet.const_comp]
    exact congrArg SSet.const hy.symm
  · change (IntervalCorrespondence.intervalEdge x ≫ advance P) ≫
      mixedInclusion P ≫ snd C Interval.{u} =
      (IntervalCorrespondence.intervalEdge y ≫ prism P) ≫ mixedInclusion P ≫ snd C Interval.{u}
    rw [Category.assoc, Category.assoc, prism_time, CartesianMonoidalCategory.lift_snd,
      advance_inclusion_assoc]
    apply stdSimplex_hom_ext_on_vertices
    intro t
    apply stdSimplex.ext
    intro i
    change ((advanceInProduct P).app (op ⦋0⦌)
      ((IntervalCorrespondence.intervalEdge x).app (op ⦋0⦌) t)).2 i = t i
    rw [intervalEdge_app_vertex, advanceInProduct_second, hx]
    exact max_eq_right (Fin.zero_le _)

private theorem advanceEdge_one {x : (mixed P) _⦋0⦌} (hx : x.val.2 = timeVertex 1) :
    IntervalCorrespondence.intervalEdge x ≫ advance P = SSet.const x := by
  apply (cancel_mono (mixedInclusion P)).1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, advance_inclusion_assoc, advanceInProduct,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
    rfl
  · simp only [Category.assoc, advance_inclusion_assoc, SSet.const_comp]
    apply stdSimplex_hom_ext_on_vertices
    intro t
    apply stdSimplex.ext
    intro i
    change ((advanceInProduct P).app (op ⦋0⦌)
      ((IntervalCorrespondence.intervalEdge x).app (op ⦋0⦌) t)).2 i =
      (SSet.const (X := Interval.{u}) x.val.2).app (op ⦋0⦌) t i
    rw [intervalEdge_app_vertex, advanceInProduct_second, hx]
    exact max_eq_left (Fin.le_last _)

private theorem extensionOfIdentity_equivalent [D.Quasicategory] {G : mixed P ⟶ D}
    {f : C ⟶ D} (hG : cylinderIn P ≫ G = identityExtensionCylinder P f) :
    Nonempty (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv (mixed P) D G) ≅
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv (mixed P) D (forgetTime P ≫ f))) := by
  have hPrism : prism P ≫ G = fst (source P) Interval.{u} ≫ sourceInclusion P ≫ f := by
    rw [← prismIn_cylinderIn P, Category.assoc, hG, prismIn_identityExtensionCylinder]
  have hTarget : targetIn P ≫ G = f := by
    rw [← targetIn_cylinderIn P, Category.assoc, hG, targetIn_identityExtensionCylinder]
  have h := functionSpaceIsoClass_eq_of_cylinder (advance P ≫ G) (by
    intro x
    have hc : ∃ z, IntervalCorrespondence.intervalEdge x ≫ advance P ≫ G = SSet.const z := by
      rcases vertex_eq_zero_or_one x.val.2 with h | h
      · have hx := (mem_fullSubcategory_obj_zero (mixedVertices P) x.val).1 x.property
        let y : (source P) _⦋0⦌ := ⟨x.val.1,
          (mem_fullSubcategory_obj_zero P x.val.1).2
            (hx.resolve_left (fun h' ↦ vertex_zero_ne_one (h.symm.trans h')))⟩
        rw [← Category.assoc, advanceEdge_zero P h (y := y) rfl, Category.assoc, hPrism,
          CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
        exact ⟨_, rfl⟩
      · rw [← Category.assoc, advanceEdge_one P h, SSet.const_comp]
        exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := hc
    have hEdge : cylinderEdge (advance P ≫ G) x = D.σ 0 z := by
      change SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge x ≫ advance P ≫ G) = _
      rw [hz, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
        SSet.yonedaEquiv_const]
    exact ⟨(Edge.InvStruct.invStructId z).ofEq (by rw [Edge.id_edge, Edge.mk'_edge, hEdge])⟩)
  rw [← Category.assoc, advance_ι₀, Category.id_comp, ← Category.assoc, advance_ι₁, Category.assoc,
    hTarget] at h
  exact Quotient.exact h

/-- **HTT Proposition 4.3.3.5(1).** The extension with target `f` and identity
edge is a left Kan extension along the full inclusion exactly when `f`
is pointwise left Kan from its strict restriction. -/
theorem identityExtensionCylinder_isLeftKan_iff [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) :
    IsLeftKanExtensionAlong (identityExtensionCylinder P f) ↔ IsPointwiseLeftKan P f := by
  refine ⟨fun h ↦ ?_, identityExtensionCylinder_isLeftKan_of_pointwise P⟩
  let : (mixed P).Quasicategory := mixedQuasicategory P
  let : Mono (cylinderIn P) := mono_cylinderIn P
  obtain ⟨G, hG, hKan⟩ := h.exists_factorization_diagram (time P) (cylinderIn P)
    (categoricalEquivalences_cylinderIn P) (cylinderIn_time P)
  obtain ⟨e⟩ := extensionOfIdentity_equivalent P hG
  have hG' := (LeftKanExtension.isLeftKanFromZeroFiber_iff_pointwise (time P) G).1 hKan
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  let Q := LeftKanExtension.zeroVertices (time P)
  have hEq := isPointwiseRelativeLeftKanExtension_iff_of_homotopyIso Q (terminal.from D) e
  have hF := hEq.1 (by simpa only [terminal.comp_from] using hG')
  apply (isLeftKanFromZeroFiber_forgetTime_iff P f).1
  apply (LeftKanExtension.isLeftKanFromZeroFiber_iff_pointwise (time P) (forgetTime P ≫ f)).2
  simpa only [terminal.comp_from] using hF

/-- **HTT Proposition 4.3.3.5(2).** A prescribed diagram on the full subcategory
has a strict pointwise left Kan extension if and only if it admits a left Kan
extension along the inclusion in the time-one cylinder sense. -/
theorem exists_leftKanExtensionAlong_iff [C.Quasicategory] [D.Quasicategory]
    (f₀ : source P ⟶ D) :
    (∃ F : LeftExtensionCylinder (sourceInclusion P) ⟶ D,
      LeftExtensionCylinder.sourceIn (sourceInclusion P) ≫ F = f₀ ∧ IsLeftKanExtensionAlong F) ↔
    (∃ f : C ⟶ D, sourceInclusion P ≫ f = f₀ ∧ IsPointwiseLeftKan P f) := by
  constructor
  · rintro ⟨F, hF, hKan⟩
    let : (mixed P).Quasicategory := mixedQuasicategory P
    let : Mono (cylinderIn P) := mono_cylinderIn P
    obtain ⟨G, hG, hKG⟩ := hKan.exists_factorization_diagram (time P) (cylinderIn P)
      (categoricalEquivalences_cylinderIn P) (cylinderIn_time P)
    have h₀ : sourceIn P ≫ G = f₀ := by
      rw [← sourceIn_cylinderIn P, Category.assoc, hG, hF]
    let : (⊤_ SSet.{u}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
    have hP : categoricalFibrations (terminal.from D) :=
      (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
    have hBase : f₀ ≫ terminal.from D = sourceInclusion P ≫ terminal.from C :=
      terminalIsTerminal.hom_ext _ _
    have hColim : HasRelativeCommaColimits P f₀ (terminal.from D) (terminal.from C) := by
      intro x
      let c := simplicialJoinBifunctor.map ((strictTimeOneLinkIso P x).inv ×ₘ 𝟙 Point.{u}) ≫
        linkEvaluation (LeftKanExtension.zeroFiberInclusion (time P)) (mixedPoint P x) ≫ G
      have hc : IsColimitDiagram
          (linkEvaluation (LeftKanExtension.zeroFiberInclusion (time P)) (mixedPoint P x) ≫ G) := by
        rw [mixedPoint_eq]
        exact hKG (pureVertex P x)
      refine ⟨c, ?_, terminalIsTerminal.hom_ext _ _, (absolute_iff_relative c).2 ?_⟩
      · dsimp only [c]
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
          linkEvaluation_inl_assoc, strictTimeOneLinkIso_inv_projection_assoc]
        change linkProjection (sourceInclusion P) (ambientPoint x) ≫ sourceIn P ≫ G =
          linkProjection (sourceInclusion P) (ambientPoint x) ≫ f₀
        rw [h₀]
      · exact (isColimitDiagram_restrict_iff
          (isCofinal_of_isIso (strictTimeOneLinkIso P x).inv) _).1 hc
    obtain ⟨f, h⟩ := (exists_pointwiseRelativeLeftKanExtension_iff P f₀ _ _ hP hBase).2 hColim
    exact ⟨f, h.prefix_eq, fun x ↦ (absolute_iff_relative _).1 (h.pointwise x)⟩
  · rintro ⟨f, hf₀, hf⟩
    refine ⟨identityExtensionCylinder P f, ?_, identityExtensionCylinder_isLeftKan_of_pointwise P hf⟩
    rw [identityExtensionCylinder, ← Category.assoc _ (cylinderIn P), sourceIn_cylinderIn,
      ← Category.assoc, sourceIn_forgetTime, hf₀]

/-- The original left-extension data with target `f` and the identity edge. -/
@[expose]
def identityLeftExtension (f : C ⟶ D) : LeftExtension (sourceInclusion P) (sourceInclusion P ≫ f) where
  target := f
  edge := Edge.id (functionSpaceVertexEquiv (source P) D (sourceInclusion P ≫ f))

@[simp]
theorem identityLeftExtension_toCylinder (f : C ⟶ D) :
    (identityLeftExtension P f).toCylinder = identityExtensionCylinder P f := by
  apply (LeftExtensionCylinder.isPushout (sourceInclusion P)).hom_ext
  · rw [LeftExtension.prismIn_toCylinder, prismIn_identityExtensionCylinder]
    change uncurry (yonedaEquiv.symm (((ihom (source P)).obj D).σ 0
      (functionSpaceVertexEquiv (source P) D (sourceInclusion P ≫ f)))) = _
    have h : yonedaEquiv.symm (((ihom (source P)).obj D).σ 0
        (functionSpaceVertexEquiv (source P) D (sourceInclusion P ≫ f))) =
      (SSet.const (X := Interval.{u}) (stdSimplex.obj₀Equiv.symm 0) : Interval.{u} ⟶ Point.{u}) ≫
        LeanFormalizations.Quasicategories.functionSpaceDiagramPoint (sourceInclusion P ≫ f) := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, show (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        Interval.{u} ⟶ Point.{u}) = stdSimplex.σ 0 from stdSimplex.isTerminalObj₀.hom_ext _ _,
        stdSimplex.yonedaEquiv_σ_comp]
      simp only [LeanFormalizations.Quasicategories.functionSpaceDiagramPoint,
        Equiv.apply_symm_apply]
    rw [h, LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint]
  · rw [LeftExtension.targetIn_toCylinder, targetIn_identityExtensionCylinder]
    rfl

/-- **HTT Proposition 4.3.3.5(1).** The identity edge on the literal restriction
of `f` presents a left Kan extension along the given full inclusion exactly
when `f` is pointwise left Kan. -/
theorem identityLeftExtension_isLeftKan_iff [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) :
    (identityLeftExtension P f).IsLeftKan ↔ IsPointwiseLeftKan P f := by
  change IsLeftKanExtensionAlong (identityLeftExtension P f).toCylinder ↔ _
  rw [identityLeftExtension_toCylinder, identityExtensionCylinder_isLeftKan_iff]

/-- **HTT Proposition 4.3.3.5(2).** The two notions of existence agree for
the prescribed source diagram, using the actual left-extension data. -/
theorem exists_leftExtension_isLeftKan_iff [C.Quasicategory] [D.Quasicategory]
    (f₀ : source P ⟶ D) :
    (∃ e : LeftExtension (sourceInclusion P) f₀, e.IsLeftKan) ↔
    (∃ f : C ⟶ D, sourceInclusion P ≫ f = f₀ ∧ IsPointwiseLeftKan P f) := by
  rw [← exists_leftKanExtensionAlong_iff P f₀]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e.toCylinder, e.sourceIn_toCylinder, he⟩
  · rintro ⟨F, hF, hKan⟩
    let a : {F : LeftExtensionCylinder (sourceInclusion P) ⟶ D //
        LeftExtensionCylinder.sourceIn (sourceInclusion P) ≫ F = f₀} := ⟨F, hF⟩
    let e := LeftExtension.cylinderEquiv.symm a
    refine ⟨e, ?_⟩
    have h : e.toCylinder = F := by
      simpa only [LeftExtension.cylinderEquiv_apply_val] using
        congrArg Subtype.val (LeftExtension.cylinderEquiv.apply_symm_apply a)
    change IsLeftKanExtensionAlong e.toCylinder
    rw [h]
    exact hKan

end

end HigherToposTheory.FullInclusionKanExtension
