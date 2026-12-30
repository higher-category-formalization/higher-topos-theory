module

public import HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
public import HigherToposTheory.Chapter1.SimplicialMappingPathComparison
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import HigherToposTheory.Chapter1.GeometricKanLifting
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Simplicial models for iterated diagonals

The boundary of a simplicial cube in positive dimension is the pushout
product of the interval endpoints with the previous cubical boundary.
Taking the right adjoint one interval at a time reduces boundary lifting to
surjectivity on components of every iterated endpoint comparison. For a Kan
fibration, that comparison models the strict self-pullback diagonal.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.PullbackStableSaturation.KanDiagonals

noncomputable section

private def joinCubeCoordinate {d : ℕ} (b : Fin 2) (s : Set (ULift.{u} (Fin d))) :
    Set (ULift.{u} (Fin (d + 1))) :=
  {i | Fin.cases (b = 1) (fun j ↦ ULift.up j ∈ s) i.down}

@[simp] private theorem mem_joinCubeCoordinate_zero {d : ℕ}
    (b : Fin 2) (s : Set (ULift.{u} (Fin d))) :
    ULift.up (0 : Fin (d + 1)) ∈ joinCubeCoordinate b s ↔ b = 1 := Iff.rfl

@[simp] private theorem mem_joinCubeCoordinate_succ {d : ℕ}
    (b : Fin 2) (s : Set (ULift.{u} (Fin d))) (j : Fin d) :
    ULift.up j.succ ∈ joinCubeCoordinate b s ↔ ULift.up j ∈ s := Iff.rfl

private def splitCubeCoordinate (d : ℕ) :
    (Fin 2 × Set (ULift.{u} (Fin d))) ≃o Set (ULift.{u} (Fin (d + 1))) where
  toFun x := joinCubeCoordinate x.1 x.2
  invFun s := by
    classical
    exact (if ULift.up (0 : Fin (d + 1)) ∈ s then 1 else 0, ULift.up ∘ Fin.succ ∘ ULift.down ⁻¹' s)
  left_inv x := by
    classical
    rcases x with ⟨b, s⟩
    apply Prod.ext
    · change (if ULift.up (0 : Fin (d + 1)) ∈ joinCubeCoordinate b s then 1 else 0) = b
      fin_cases b <;> simp
    · ext i
      obtain ⟨j⟩ := i
      exact mem_joinCubeCoordinate_succ b s j
  right_inv s := by
    classical
    ext i
    obtain ⟨j⟩ := i
    cases j using Fin.cases with
    | zero => by_cases h : ULift.up (0 : Fin (d + 1)) ∈ s <;> simp [h]
    | succ j => exact mem_joinCubeCoordinate_succ _ _ j
  map_rel_iff' {x y} := by
    change joinCubeCoordinate x.1 x.2 ⊆ joinCubeCoordinate y.1 y.2 ↔
      x.1 ≤ y.1 ∧ x.2 ⊆ y.2
    constructor
    · intro h
      refine ⟨?_, fun i hi ↦ ?_⟩
      · obtain ⟨b, X⟩ := x
        obtain ⟨c, Y⟩ := y
        change b ≤ c
        have h0 : b = 1 → c = 1 := fun hb ↦ (mem_joinCubeCoordinate_zero c Y).1
          (h ((mem_joinCubeCoordinate_zero b X).2 hb))
        fin_cases b <;> fin_cases c <;> simp_all
      · obtain ⟨j⟩ := i
        exact (mem_joinCubeCoordinate_succ y.1 y.2 j).1
          (h ((mem_joinCubeCoordinate_succ x.1 x.2 j).2 hi))
    · rintro ⟨h₀, hs⟩ ⟨j⟩ hj
      cases j using Fin.cases with
      | zero =>
        simp only [mem_joinCubeCoordinate_zero] at hj ⊢
        rw [hj] at h₀
        exact le_antisymm (Fin.le_last _) h₀
      | succ j =>
        exact (mem_joinCubeCoordinate_succ y.1 y.2 j).2
          (hs ((mem_joinCubeCoordinate_succ x.1 x.2 j).1 hj))

private def cubeProductEquiv (d n : ℕ) :
    ((Δ[1] : SSet.{u}) _⦋n⦌ × (simplicialCube.{u} d) _⦋n⦌) ≃ (simplicialCube.{u} (d + 1)) _⦋n⦌ where
  toFun x := ((splitCubeCoordinate d).monotone.comp ((SSet.stdSimplex.monotone_apply x.1).prodMk x.2.monotone)).functor
  invFun x :=
    ⟨stdSimplex.objMk ⟨fun i ↦ ((splitCubeCoordinate d).symm (x.obj i)).1,
        monotone_fst.comp ((splitCubeCoordinate d).symm.monotone.comp x.monotone)⟩,
      (monotone_snd.comp ((splitCubeCoordinate d).symm.monotone.comp x.monotone)).functor⟩
  left_inv x := by
    apply Prod.ext
    · apply SSet.stdSimplex.ext
      intro i
      exact congrArg Prod.fst ((splitCubeCoordinate d).symm_apply_apply (x.1 i, x.2.obj i))
    · refine CategoryTheory.Functor.ext ?_ ?_
      · intro i
        exact congrArg Prod.snd ((splitCubeCoordinate d).symm_apply_apply (x.1 i, x.2.obj i))
      · intros
        subsingleton
  right_inv x := by
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro i
      exact (splitCubeCoordinate d).apply_symm_apply (x.obj i)
    · intros
      subsingleton

private def cubeProductIso (d : ℕ) :
    (Δ[1] : SSet.{u}) ⊗ simplicialCube.{u} d ≅ simplicialCube.{u} (d + 1) :=
  NatIso.ofComponents
    (fun ⟨⟨n⟩⟩ ↦ Equiv.toIso (cubeProductEquiv d n))
    (by
      intro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ f
      apply ConcreteCategory.hom_ext
      intro x
      refine CategoryTheory.Functor.ext ?_ ?_
      · intro i
        rfl
      · intros
        subsingleton)

abbrev intervalEndpoints : (Δ[1] : SSet.{u}).Subcomplex :=
  Subcomplex.range endpointInclusion.{u}

private theorem mem_intervalEndpoints {n : ℕ} (s : (Δ[1] : SSet.{u}) _⦋n⦌) :
    s ∈ intervalEndpoints.obj (op ⦋n⦌) ↔ s 0 = 1 ∨ s (Fin.last n) = 0 := by
  change (∃ b : ULift Bool, endpointInclusion.app (op ⦋n⦌) b = s) ↔ _
  have hEval (b : ULift Bool) (i : Fin (n + 1)) :
      (endpointInclusion.app (op ⦋n⦌) b) i = if b.down then 1 else 0 := by
    obtain ⟨b⟩ := b
    cases b
    · change ((SSet.const (X := endpointPair.{u}) ((stdSimplex.obj₀Equiv (n := 1)).symm 0)).app (op ⦋n⦌) ⟨false⟩) i = 0
      rfl
    · change ((SSet.const (X := endpointPair.{u}) ((stdSimplex.obj₀Equiv (n := 1)).symm 1)).app (op ⦋n⦌) ⟨true⟩) i = 1
      rfl
  constructor
  · rintro ⟨⟨b⟩, rfl⟩
    cases b
    · right
      exact hEval _ _
    · left
      exact hEval _ _
  · rintro (h | h)
    · refine ⟨⟨true⟩, ?_⟩
      apply stdSimplex.ext
      intro i
      rw [hEval]
      dsimp
      exact le_antisymm (by simpa only [h] using (stdSimplex.monotone_apply s (Fin.zero_le i))) (Fin.le_last _)
    · refine ⟨⟨false⟩, ?_⟩
      apply stdSimplex.ext
      intro i
      rw [hEval]
      dsimp
      exact le_antisymm (Fin.zero_le _) (by simpa only [h] using (stdSimplex.monotone_apply s (Fin.le_last i)))

private theorem mem_simplicialCubeBoundary {d n : ℕ} (s : (simplicialCube.{u} d) _⦋n⦌) :
    s ∈ (simplicialCubeBoundary d).obj (op ⦋n⦌) ↔
      (∃ i : Fin d, ULift.up i ∈ s.obj 0) ∨ (∃ i : Fin d, ULift.up i ∉ s.obj (Fin.last n)) := by
  simp [simplicialCubeBoundary, Subfunctor.iSup_obj, simplicialCubeUpperFace,
    simplicialCubeLowerFace]

set_option backward.isDefEq.respectTransparency false in
private theorem cubeBoundary_preimage_cubeProduct (d : ℕ) :
    (simplicialCubeBoundary.{u} (d + 1)).preimage (cubeProductIso d).hom =
      intervalEndpoints.unionProd (simplicialCubeBoundary d) := by
  ext ⟨⟨n⟩⟩ x
  rw [Subcomplex.mem_unionProd_iff]
  let s := x.1
  let c := x.2
  change (cubeProductEquiv d n (s, c)) ∈ (simplicialCubeBoundary (d + 1)).obj (op ⦋n⦌) ↔
      c ∈ (simplicialCubeBoundary d).obj (op ⦋n⦌) ∨ s ∈ intervalEndpoints.obj (op ⦋n⦌)
  rw [mem_simplicialCubeBoundary, mem_simplicialCubeBoundary, mem_intervalEndpoints]
  change ((∃ i : Fin (d + 1), ULift.up i ∈ joinCubeCoordinate (s 0) (c.obj 0)) ∨
      (∃ i : Fin (d + 1), ULift.up i ∉ joinCubeCoordinate (s (Fin.last n)) (c.obj (Fin.last n)))) ↔ _
  have hFin (a : Fin (d + 1) → Prop) : (∃ i, a i) ↔ a 0 ∨ ∃ j : Fin d, a j.succ := by
    constructor
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => exact Or.inl hi
      | succ j => exact Or.inr ⟨j, hi⟩
    · rintro (h | ⟨j, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨j.succ, h⟩
  rw [hFin, hFin]
  simp only [mem_joinCubeCoordinate_zero, mem_joinCubeCoordinate_succ]
  have hLast : s (Fin.last n) ≠ 1 ↔ s (Fin.last n) = 0 := by
    generalize s (Fin.last n) = i
    fin_cases i <;> decide
  tauto

private def cubeBoundaryProductIso (d : ℕ) :
    Arrow.mk ((intervalEndpoints.unionProd (simplicialCubeBoundary d)).ι) ≅
      Arrow.mk ((simplicialCubeBoundary.{u} (d + 1)).ι) := by
  let e := cubeProductIso.{u} d
  let B := simplicialCubeBoundary.{u} (d + 1)
  let top := eqToIso (congrArg SSet.Subcomplex.toSSet (cubeBoundary_preimage_cubeProduct d).symm) ≪≫
    subcomplexPreimageIso e B
  refine Arrow.isoMk top e ?_
  have ι_eq {X : SSet.{u}} {A B : X.Subcomplex} (w : A = B) :
      B.ι = (eqToIso (congrArg SSet.Subcomplex.toSSet w.symm)).hom ≫ A.ι := by
    cases w
    simp
  symm
  change (intervalEndpoints.unionProd (simplicialCubeBoundary d)).ι ≫ e.hom =
    (eqToIso (congrArg SSet.Subcomplex.toSSet (cubeBoundary_preimage_cubeProduct d).symm)).hom ≫
      (subcomplexPreimageIso e B).hom ≫ B.ι
  rw [ι_eq (cubeBoundary_preimage_cubeProduct d)]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (subcomplexComparison_ι e.hom le_rfl).symm)

abbrev intervalCotensor {X Y : SSet.{u}} (p : X ⟶ Y) :=
  CategoryTheory.Functor.PullbackObjObj.ofHasPullback internalHom intervalEndpoints.ι p

def iteratedIntervalCotensor (p : Arrow SSet.{u}) (n : ℕ) : Arrow SSet.{u} :=
  match n with
  | 0 => p
  | n + 1 => iteratedIntervalCotensor (Arrow.mk (intervalCotensor p.hom).π) n
termination_by n

private theorem boundaryZero_lifts_of_components {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    (h : Function.Surjective (SSet.mapπ₀ p)) : HasLiftingProperty (boundary 0).ι p := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨c, hc⟩ := h (π₀.mk (SSet.yonedaEquiv b))
  obtain ⟨x, hx⟩ := exists_vertex_of_mapπ₀_eq p c hc
  let i := SSet.yonedaEquiv.symm x
  have hInitial : IsInitial (boundary.{u} 0 : SSet.{u}) := by
    rw [boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  exact ⟨⟨i, hInitial.hom_ext _ _, SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx])⟩⟩

private def cubeZeroBoundaryIso :
    Arrow.mk (boundary.{u} 0).ι ≅ Arrow.mk (simplicialCubeBoundary.{u} 0).ι := by
  have h : IsIso (simplicialCubeToSimplex.{u} 0) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    rintro ⟨⟨n⟩⟩
    apply (isIso_iff_bijective _).2
    have hEq (x y : (simplicialCube.{u} 0) _⦋n⦌) : x = y := by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      ext ⟨j⟩
      exact Fin.elim0 j
    refine ⟨fun a b _ ↦ hEq a b, fun x ↦ ⟨(monotone_const (c := (∅ : Set (ULift (Fin 0))))).functor, ?_⟩⟩
    exact stdSimplex.ext _ _ (fun i ↦ Fin.fin_one_eq_zero _ |>.trans (Fin.fin_one_eq_zero _).symm)
  have hStd : IsInitial (boundary.{u} 0 : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  have hCube : IsInitial (simplicialCubeBoundary.{u} 0 : SSet.{u}) := by
    rw [show simplicialCubeBoundary.{u} 0 = ⊥ by simp [simplicialCubeBoundary]]
    exact Subcomplex.isInitialBot
  exact Arrow.isoMk (hStd.uniqueUpToIso hCube) (asIso (simplicialCubeToSimplex 0)).symm (hStd.hom_ext _ _)

private theorem lifts_cubicalBoundary_of_iterated_components (d : ℕ) {X Y : SSet.{u}}
    (p : X ⟶ Y) [Fibration p] [X.KanComplex] [Y.KanComplex]
    (h : Function.Surjective (SSet.mapπ₀ (iteratedIntervalCotensor (Arrow.mk p) d).hom)) :
    HasLiftingProperty (simplicialCubeBoundary d).ι p := by
  induction d generalizing X Y with
  | zero =>
    have e : iteratedIntervalCotensor (Arrow.mk p) 0 = Arrow.mk p :=
      iteratedIntervalCotensor.eq_1 _
    have hc := (congrArg (fun a : Arrow SSet.{u} ↦ Function.Surjective (mapπ₀ a.hom)) e).mp h
    exact (HasLiftingProperty.iff_of_arrow_iso_left cubeZeroBoundaryIso p).1 (boundaryZero_lifts_of_components p hc)
  | succ d ih =>
    let E := intervalCotensor p
    let : Fibration E.π := fibration_pullbackObjObjπ E
    let : Fibration E.snd := (SSet.modelCategoryQuillen.fibration_iff _).2
      (SSet.modelCategoryQuillen.J.rlp.of_isPullback E.isPullback
        ((SSet.modelCategoryQuillen.fibration_iff ((ihom intervalEndpoints.toSSet).map p)).1 inferInstance))
    let : ((internalHom.obj (op (Δ[1] : SSet.{u}))).obj X).KanComplex :=
      inferInstanceAs (((ihom (Δ[1] : SSet.{u})).obj X).KanComplex)
    let : ((internalHom.obj (op (Δ[1] : SSet.{u}))).obj Y).KanComplex :=
      inferInstanceAs (((ihom (Δ[1] : SSet.{u})).obj Y).KanComplex)
    let : E.pt.KanComplex := isFibrant_of_fibration E.snd
    let b := Subcomplex.unionProd.pushoutObjObj intervalEndpoints (simplicialCubeBoundary d)
    have hl : HasLiftingProperty (simplicialCubeBoundary d).ι E.π := ih E.π (by
      rw [iteratedIntervalCotensor] at h
      exact h)
    rw [← internalHomAdjunction₂.hasLiftingProperty_iff b E, Subcomplex.unionProd.pushoutObjObj_ι] at hl
    exact (HasLiftingProperty.iff_of_arrow_iso_left (cubeBoundaryProductIso d) p).1 hl

/-- Surjectivity on components for every iterated interval endpoint comparison
of a Kan fibration gives every cubical boundary lift. -/
theorem rlp_monomorphisms_of_iterated_interval_components {X Y : SSet.{u}}
    (p : X ⟶ Y) [Fibration p] [X.KanComplex] [Y.KanComplex]
    (h : ∀ d, Function.Surjective (SSet.mapπ₀ (iteratedIntervalCotensor (Arrow.mk p) d).hom)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp p :=
  (cubicalBoundary_lifting_iff_rlp_monomorphisms p).1
    (fun d ↦ lifts_cubicalBoundary_of_iterated_components d p (h d))

open CartesianMonoidalCategory (fst snd lift)
open SimplicialMappingPath (paths constantPath)

private def rangeEndpointCotensorIso :
    ihom intervalEndpoints.{u}.toSSet ≅ ihom endpointPair.{u} where
  hom := pre (Subcomplex.toRange endpointInclusion.{u})
  inv := pre (inv (Subcomplex.toRange endpointInclusion.{u}))
  hom_inv_id := by rw [← pre_map, IsIso.inv_hom_id, pre_id]
  inv_hom_id := by rw [← pre_map, IsIso.hom_inv_id, pre_id]

private def rangeEndpointsIso (X : SSet.{u}) :
    (ihom intervalEndpoints.{u}.toSSet).obj X ≅ X ⊗ X :=
  (rangeEndpointCotensorIso.app X) ≪≫ discreteEvaluationsIso X

private theorem rangeEndpointsIso_hom (X : SSet.{u}) :
    (rangeEndpointsIso X).hom = (pre (Subcomplex.toRange endpointInclusion.{u})).app X ≫
      (discreteEvaluationsIso X).hom := rfl

private theorem rangeEndpointsIso_natural {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom intervalEndpoints.{u}.toSSet).map f ≫ (rangeEndpointsIso Y).hom =
      (rangeEndpointsIso X).hom ≫ (f ⊗ₘ f) := by
  rw [rangeEndpointsIso_hom, rangeEndpointsIso_hom]
  rw [← Category.assoc, ← pre_comm_ihom_map, Category.assoc, Category.assoc]
  congr 1

private theorem intervalEndpoints_pre (X : SSet.{u}) :
    (pre intervalEndpoints.{u}.ι).app X ≫ (rangeEndpointsIso X).hom = arrowEndpoints X := by
  rw [rangeEndpointsIso_hom]
  rw [← Category.assoc, arrowEndpoints_eq_pre]
  congr 1

private abbrev constantEndpointPair (Y : SSet.{u}) :
    Y ⟶ (ihom intervalEndpoints.{u}.toSSet).obj Y :=
  constantPath Y ≫ (pre intervalEndpoints.{u}.ι).app Y

private theorem constantEndpointPair_eval (Y : SSet.{u}) :
    constantEndpointPair Y ≫ (rangeEndpointsIso Y).hom = lift (𝟙 Y) (𝟙 Y) := by
  rw [Category.assoc, intervalEndpoints_pre]
  apply CartesianMonoidalCategory.hom_ext
  · change constantPath Y ≫ lift (arrowEndpoint Y 0) (arrowEndpoint Y 1) ≫ fst Y Y = _
    simp only [CartesianMonoidalCategory.lift_fst, SimplicialMappingPath.constantPath_endpoint]
  · change constantPath Y ≫ lift (arrowEndpoint Y 0) (arrowEndpoint Y 1) ≫ snd Y Y = _
    simp only [CartesianMonoidalCategory.lift_snd, SimplicialMappingPath.constantPath_endpoint]

theorem constantPath_homotopyInverse (X : SSet.{u}) [X.KanComplex] :
    HasSimplicialHomotopyInverse (constantPath X) := by
  have r := rlp_monomorphisms_sourceEndpoint X
  let : Fibration (arrowEndpoint X 0) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ r)
  have h := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 r
  apply (hasSimplicialHomotopyInverse_iff_geometric _).2
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at h ⊢
  let : IsIso (toKanHomotopyCategory.map (arrowEndpoint X 0)) := h
  have hcomp : IsIso (toKanHomotopyCategory.map (constantPath X) ≫
      toKanHomotopyCategory.map (arrowEndpoint X 0)) := by
    rw [← Functor.map_comp, SimplicialMappingPath.constantPath_endpoint]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (arrowEndpoint X 0))

private abbrev strictEndpointBase {X Y : SSet.{u}} (p : X ⟶ Y) :=
  pullback ((ihom intervalEndpoints.{u}.toSSet).map p) (constantEndpointPair Y)

set_option backward.isDefEq.respectTransparency false in
private def strictEndpointBaseComparison {X Y : SSet.{u}} (p : X ⟶ Y) :
    strictEndpointBase p ⟶ (intervalCotensor p).pt :=
  pullback.map ((ihom _).map p) (constantEndpointPair Y) ((ihom _).map p)
    ((pre intervalEndpoints.ι).app Y) (𝟙 _) (constantPath Y) (𝟙 _)
    (by simp) (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
private theorem strictEndpointBaseComparison_homotopyInverse {X Y : SSet.{u}} (p : X ⟶ Y)
    [X.KanComplex] [Y.KanComplex] [Fibration p] :
    HasSimplicialHomotopyInverse (strictEndpointBaseComparison p) := by
  unfold strictEndpointBaseComparison
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (constantPath Y) (𝟙 _) (𝟙 _)
    (Category.comp_id _).symm (by simp) (constantPath_homotopyInverse Y)
    (hasSimplicialHomotopyInverse_of_isIso _) (hasSimplicialHomotopyInverse_of_isIso _)

private abbrev strictEndpointPair {X Y : SSet.{u}} (p : X ⟶ Y) : strictEndpointBase p ⟶ X ⊗ X :=
  pullback.fst _ _ ≫ (rangeEndpointsIso X).hom

private theorem strictEndpointPair_compatibility {X Y : SSet.{u}} (p : X ⟶ Y) :
    strictEndpointPair p ≫ (p ⊗ₘ p) = pullback.snd _ _ ≫ lift (𝟙 Y) (𝟙 Y) := by
  change (pullback.fst _ _ ≫ (rangeEndpointsIso X).hom) ≫ _ = _
  rw [Category.assoc, ← rangeEndpointsIso_natural, ← Category.assoc, pullback.condition,
    Category.assoc, constantEndpointPair_eval]

private abbrev strictEndpointFst {X Y : SSet.{u}} (p : X ⟶ Y) : strictEndpointBase p ⟶ X :=
  strictEndpointPair p ≫ fst X X

private abbrev strictEndpointSnd {X Y : SSet.{u}} (p : X ⟶ Y) : strictEndpointBase p ⟶ X :=
  strictEndpointPair p ≫ snd X X

@[reassoc] private theorem strictEndpointFst_over {X Y : SSet.{u}} (p : X ⟶ Y) :
    strictEndpointFst p ≫ p = pullback.snd _ _ := by
  simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    using congrArg (· ≫ fst Y Y) (strictEndpointPair_compatibility p)

@[reassoc] private theorem strictEndpointSnd_over {X Y : SSet.{u}} (p : X ⟶ Y) :
    strictEndpointSnd p ≫ p = pullback.snd _ _ := by
  simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    using congrArg (· ≫ snd Y Y) (strictEndpointPair_compatibility p)

private def strictEndpointLift {T X Y : SSet.{u}} {p : X ⟶ Y} (a b : T ⟶ X) (w : a ≫ p = b ≫ p) :
    T ⟶ strictEndpointBase p :=
  pullback.lift (lift a b ≫ (rangeEndpointsIso X).inv) (b ≫ p) (by
    apply (cancel_mono (rangeEndpointsIso Y).hom).1
    rw [Category.assoc, Category.assoc, Category.assoc, rangeEndpointsIso_natural,
      Iso.inv_hom_id_assoc, constantEndpointPair_eval]
    apply CartesianMonoidalCategory.hom_ext
    · simp [w]
    · simp)

@[reassoc] private theorem strictEndpointLift_pair {T X Y : SSet.{u}} {p : X ⟶ Y} (a b : T ⟶ X)
    (w : a ≫ p = b ≫ p) :
    strictEndpointLift a b w ≫ strictEndpointPair p = lift a b := by
  change strictEndpointLift a b w ≫ pullback.fst _ _ ≫ _ = _
  rw [← Category.assoc, strictEndpointLift, pullback.lift_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem strictEndpointBase_isPullback {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsPullback (strictEndpointFst p) (strictEndpointSnd p) p p := by
  let w := (strictEndpointFst_over p).trans (strictEndpointSnd_over p).symm
  apply IsPullback.of_isLimit' ⟨w⟩
  refine PullbackCone.IsLimit.mk w (fun c ↦ strictEndpointLift c.fst c.snd c.condition) ?_ ?_ ?_
  · intro c
    exact (strictEndpointLift_pair_assoc c.fst c.snd c.condition (fst X X)).trans (CartesianMonoidalCategory.lift_fst _ _)
  · intro c
    exact (strictEndpointLift_pair_assoc c.fst c.snd c.condition (snd X X)).trans (CartesianMonoidalCategory.lift_snd _ _)
  · intro c m hm hn
    apply pullback.hom_ext
    · apply (cancel_mono (rangeEndpointsIso X).hom).1
      rw [Category.assoc, Category.assoc, strictEndpointLift_pair]
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst, Category.assoc]
        exact hm
      · rw [CartesianMonoidalCategory.lift_snd, Category.assoc]
        exact hn
    · rw [← strictEndpointSnd_over p, ← Category.assoc, hn]
      simp [strictEndpointLift]

private abbrev strictEndpointDiagonal {X Y : SSet.{u}} (p : X ⟶ Y) : X ⟶ strictEndpointBase p :=
  strictEndpointLift (p := p) (𝟙 X) (𝟙 X) rfl

private theorem strictEndpointDiagonal_fst {X Y : SSet.{u}} (p : X ⟶ Y) :
    strictEndpointDiagonal p ≫ pullback.fst _ _ = constantEndpointPair X := by
  apply (cancel_mono (rangeEndpointsIso X).hom).1
  rw [Category.assoc, constantEndpointPair_eval]
  exact strictEndpointLift_pair (𝟙 X) (𝟙 X) rfl

set_option backward.isDefEq.respectTransparency false in
private theorem strictEndpointDiagonal_commutes {X Y : SSet.{u}} (p : X ⟶ Y) :
    strictEndpointDiagonal p ≫ strictEndpointBaseComparison p =
      constantPath X ≫ (intervalCotensor p).π := by
  let E := intervalCotensor p
  apply E.hom_ext
  · rw [Category.assoc, Category.assoc, E.π_fst]
    change _ ≫ (pullback.map _ _ _ _ _ _ _ (by simp) (Category.comp_id _)) ≫ pullback.fst _ _ = _
    simp only [pullback.map, pullback.lift_fst, Category.comp_id, strictEndpointDiagonal_fst]
    rfl
  · rw [Category.assoc, Category.assoc, E.π_snd]
    change _ ≫ (pullback.map _ _ _ _ _ _ _ (by simp) (Category.comp_id _)) ≫ pullback.snd _ _ = _
    simp only [pullback.map, pullback.lift_snd, ← Category.assoc, strictEndpointLift, Category.id_comp]
    exact (SimplicialMappingPath.constantPath_naturality p).symm

set_option backward.isDefEq.respectTransparency false in
/-- The interval endpoint comparison of a Kan fibration represents the
diagonal of its strict self-pullback. Both maps in the comparison square
are simplicial homotopy equivalences. -/
theorem exists_strictDiagonalComparison {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (p : X ⟶ Y) [Fibration p] :
    ∃ (P : SSet.{u}) (l r : P ⟶ X) (d : X ⟶ P) (j : P ⟶ (intervalCotensor p).pt),
      P.KanComplex ∧ IsPullback l r p p ∧ d ≫ l = 𝟙 X ∧ d ≫ r = 𝟙 X ∧
      HasSimplicialHomotopyInverse j ∧ d ≫ j = constantPath X ≫ (intervalCotensor p).π := by
  let q := pullback.snd ((ihom intervalEndpoints.{u}.toSSet).map p) (constantEndpointPair Y)
  let : Fibration q := kanFibration_pullback_snd ((ihom intervalEndpoints.{u}.toSSet).map p)
    (constantEndpointPair Y)
  refine ⟨strictEndpointBase p, strictEndpointFst p, strictEndpointSnd p, strictEndpointDiagonal p,
    strictEndpointBaseComparison p, isFibrant_of_fibration q, strictEndpointBase_isPullback p, ?_, ?_,
    strictEndpointBaseComparison_homotopyInverse p, strictEndpointDiagonal_commutes p⟩
  · exact (strictEndpointLift_pair_assoc (𝟙 X) (𝟙 X) rfl (fst X X)).trans (CartesianMonoidalCategory.lift_fst _ _)
  · exact (strictEndpointLift_pair_assoc (𝟙 X) (𝟙 X) rfl (snd X X)).trans (CartesianMonoidalCategory.lift_snd _ _)

end

end HigherToposTheory.PullbackStableSaturation.KanDiagonals
