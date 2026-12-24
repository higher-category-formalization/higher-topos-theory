module

public import HigherToposTheory.Chapter7.EilenbergMacLaneGroupObjects
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import all HigherToposTheory.Chapter7.EilenbergMacLaneObjects

/-!
# Eilenberg-MacLane objects as group objects
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Restriction of an equivalence to full subcategories -/

/-- The inclusion of nested full subcategories is fully faithful. -/
private theorem isFullyFaithful_homOfLE_fullSubcategory {A : SSet.{u}} [A.Quasicategory]
    {P P' : ObjectProperty A.HomotopyCategory} (h : fullSubcategory A P' ≤ fullSubcategory A P) :
    SimplicialMap.IsFullyFaithful (Subcomplex.homOfLE h) := by
  have : (fullSubcategory A P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have : (fullSubcategory A P' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P'
  refine SimplicialMap.IsFullyFaithful.of_comp (g := (fullSubcategory A P).ι) ?_
    (isFullyFaithful_fullSubcategory_ι P)
  exact isFullyFaithful_fullSubcategory_ι P'

/-- Let `f` be a categorical equivalence between the full subcategories `P ⊆ A` and `Q ⊆ B`, and let
`P' ⊆ P` and `Q' ⊆ Q` be smaller full subcategories which correspond to each other under `f`. Then
the restriction `g` of `f` to `P'` and `Q'` is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_restrict_fullSubcategory {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {P P' : ObjectProperty A.HomotopyCategory}
    {Q Q' : ObjectProperty B.HomotopyCategory}
    (hP : fullSubcategory A P' ≤ fullSubcategory A P)
    (hQ : fullSubcategory B Q' ≤ fullSubcategory B Q)
    {f : (fullSubcategory A P : SSet.{u}) ⟶ (fullSubcategory B Q : SSet.{u})}
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    {g : (fullSubcategory A P' : SSet.{u}) ⟶ (fullSubcategory B Q' : SSet.{u})}
    (hg : g ≫ Subcomplex.homOfLE hQ = Subcomplex.homOfLE hP ≫ f)
    (hIso : ∀ x y, Q x → Q' y → Nonempty (x ≅ y) → Q' x)
    (hPQ : ∀ a : (fullSubcategory A P : SSet.{u}) _⦋0⦌,
      Q' (HomotopyCategory.mk (f.app (op ⦋0⦌) a).1) → P' (HomotopyCategory.mk a.1)) :
    SimplicialMap.IsCategoricalEquivalence g := by
  have : (fullSubcategory A P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have : (fullSubcategory A P' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P'
  have : (fullSubcategory B Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory Q
  have : (fullSubcategory B Q' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory Q'
  obtain ⟨hff, hes⟩ := (SimplicialMap.isGeometricEquivalence_iff f).1 hf
  refine (SimplicialMap.isGeometricEquivalence_iff g).2 ⟨?_, ⟨fun y ↦ ?_⟩⟩
  · refine SimplicialMap.IsFullyFaithful.of_comp (g := Subcomplex.homOfLE hQ) ?_
      (isFullyFaithful_homOfLE_fullSubcategory hQ)
    rw [hg]
    exact (isFullyFaithful_homOfLE_fullSubcategory hP).comp hff
  · induction y using SSet.HomotopyCategory.rec with
    | mk b =>
      obtain ⟨hι⟩ := (isFullyFaithful_homOfLE_fullSubcategory hQ).ordinary
      obtain ⟨a₀, ⟨e⟩⟩ := hes.mem_essImage
        (HomotopyCategory.mk ((Subcomplex.homOfLE hQ).app (op ⦋0⦌) b))
      induction a₀ using SSet.HomotopyCategory.rec with
      | mk a =>
        have e' : HomotopyCategory.mk (f.app (op ⦋0⦌) a) ≅
          HomotopyCategory.mk ((Subcomplex.homOfLE hQ).app (op ⦋0⦌) b) := e
        have e'' := (mapHomotopyCategory (fullSubcategory B Q).ι).mapIso e'
        have hQa := hIso (HomotopyCategory.mk (f.app (op ⦋0⦌) a).1) (HomotopyCategory.mk b.1)
          ((mem_fullSubcategory_obj_zero Q _).1 (f.app (op ⦋0⦌) a).2)
          ((mem_fullSubcategory_obj_zero Q' _).1 b.2) ⟨e''⟩
        let a' : (fullSubcategory A P' : SSet.{u}) _⦋0⦌ :=
          ⟨a.1, (mem_fullSubcategory_obj_zero P' _).2 (hPQ a hQa)⟩
        have ha : (Subcomplex.homOfLE hQ).app (op ⦋0⦌) (g.app (op ⦋0⦌) a') = f.app (op ⦋0⦌) a :=
          ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌)) a'
        exact ⟨HomotopyCategory.mk a', ⟨hι.preimageIso
          (eqToIso (congrArg HomotopyCategory.mk ha) ≪≫ e')⟩⟩

/-! ### The loop group of a pointed object -/

/-- The underlying simplicial object of the Čech nerve of a pointed object is a group object. -/
theorem isGroupObject_cechUnderlyingGroupoid_of_mem_pointedObjects {C : SSet.{u}}
    [C.Quasicategory] (hLimits : GroupoidResolution.HasZeroTruncationLimits C)
    (v : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    IsGroupObject (simplicialObjectVertexEquiv C
      ((cechUnderlyingGroupoid C hLimits).app (op ⦋0⦌) v.1)) := by
  have hV := isCechNerveOf_cechNerveFunctor C hLimits v.1
  rw [cechUnderlyingGroupoid_vertex_eq]
  refine ⟨((isCechNerve_iff _).1 hV.1).1, ?_⟩
  rw [hV.degree_zero]
  exact isFinal_of_mem_pointedObjects v.2

/-- The functor `C_* ⟶ Grp(C)` which takes a pointed object `1 ⟶ X` to the underlying group object
of its Čech nerve. -/
@[expose] def pointedCechGroupObject (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) :
    (pointedObjects C : SSet.{u}) ⟶ (groupObjects C : SSet.{u}) :=
  Subcomplex.lift ((pointedObjects C).ι ≫ cechUnderlyingGroupoid C hLimits)
    (range_le_fullSubcategory_of_vertices _ _ fun v ↦
      isGroupObject_cechUnderlyingGroupoid_of_mem_pointedObjects hLimits v)

/-- `pointedCechGroupObject` is the restriction of `cechUnderlyingGroupoid`. -/
@[reassoc (attr := simp)]
theorem pointedCechGroupObject_ι (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) :
    pointedCechGroupObject C hLimits ≫ (groupObjects C).ι =
      (pointedObjects C).ι ≫ cechUnderlyingGroupoid C hLimits :=
  Subcomplex.lift_ι _ _

/-- The functor `C_* ⟶ Grp(C_*)` which takes a pointed object `1 ⟶ X` to its loop object `ΩX`, a
group object of `C_*`. It is the Čech nerve functor followed by the section `Grp(C) ⟶ Grp(C_*)` of
HTT Lemma 7.2.2.10. -/
@[expose] def loopGroupObject (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) :
    (pointedObjects C : SSet.{u}) ⟶ (groupObjects (pointedObjects C : SSet.{u}) : SSet.{u}) :=
  pointedCechGroupObject C hLimits ≫ groupObjectsSection C

/-- The underlying group object in `C` of the loop group of `1 ⟶ X` is the Čech nerve. -/
theorem loopGroupObject_forget (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) (hC : AdmitsFiniteColimits C.op) :
    loopGroupObject C hLimits ≫ groupObjectsForget C hC = pointedCechGroupObject C hLimits := by
  rw [loopGroupObject, Category.assoc, groupObjectsSection_comp_forget, Category.comp_id]

/-- The loop functor `Ω : C_* ⟶ C_*`, the value of `loopGroupObject` in degree `1`. -/
@[expose] def loopObject (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) :
    (pointedObjects C : SSet.{u}) ⟶ (pointedObjects C : SSet.{u}) :=
  loopGroupObject C hLimits ≫ (groupObjects _).ι ≫ simplicialObjectEvaluation _ 1

/-- Connected pointed objects are pointed objects. -/
theorem connectedPointedObjects_le_pointedObjects (C : SSet.{u}) :
    connectedPointedObjects C ≤ pointedObjects C := by
  rw [pointedObjects_eq_fullSubcategory]
  intro d p hp
  rw [connectedPointedObjects, mem_fullSubcategory_obj] at hp
  rw [mem_fullSubcategory_obj]
  exact fun v ↦ (stronglyFinal_iff_isFinal _).2 (hp v).1

/-- **HTT Lemmas 7.2.2.10 and 7.2.2.11(1).** The loop group functor is an equivalence from the
connected pointed objects of `C` to the group objects of `C_*`. -/
theorem ConnectivityAmbient.isCategoricalEquivalence_loopGroupObject_connectedPointed
    {C : SSet.{u}} (hC : ConnectivityAmbient C)
    (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) :
    letI := hC.quasicategory
    SimplicialMap.IsCategoricalEquivalence
      (Subcomplex.homOfLE (connectedPointedObjects_le_pointedObjects C) ≫
        loopGroupObject C hC.hasZeroTruncationLimits) := by
  let := hC.quasicategory
  exact (hC.isCategoricalEquivalence_cechUnderlyingGroupoid_connectedPointed_groupObjects
    hEffective).comp (isCategoricalEquivalence_groupObjectsSection C hC.admitsFiniteColimits_op)

/-! ### Eilenberg-MacLane objects -/

/-- Eilenberg-MacLane objects of positive degree are connected. -/
theorem eilenbergMacLaneObjects_succ_le_connectedPointedObjects (C : SSet.{u}) (m : ℕ) :
    eilenbergMacLaneObjects C (m + 1) ≤ connectedPointedObjects C := by
  intro d p hp
  rw [eilenbergMacLaneObjects, mem_fullSubcategory_obj] at hp
  rw [connectedPointedObjects, mem_fullSubcategory_obj]
  exact fun v ↦ (hp v).connectedPointedObjectProperty

/-- The degree-`k` term of the loop group of `v : 1 ⟶ X` is a pointed object of the degree-`k` term
of the Čech nerve of `v`. -/
theorem yonedaEquiv_degree_loopGroupObject {C : SSet.{u}} [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) (hC : AdmitsFiniteColimits C.op)
    (v : (pointedObjects C : SSet.{u}) _⦋0⦌) (k : ℕ) :
    (arrowEndpoint C 1).app (op ⦋0⦌) (SSet.yonedaEquiv ((simplicialObjectVertexEquiv
      (pointedObjects C : SSet.{u})
        ((loopGroupObject C hLimits).app (op ⦋0⦌) v).1).degree k)).1 =
      SSet.yonedaEquiv ((simplicialObjectVertexEquiv C
        ((cechUnderlyingGroupoid C hLimits).app (op ⦋0⦌) v.1)).degree k) := by
  have hforget : (groupObjectsForget C hC).app (op ⦋0⦌)
      ((loopGroupObject C hLimits).app (op ⦋0⦌) v) =
        (pointedCechGroupObject C hLimits).app (op ⦋0⦌) v := by
    rw [← loopGroupObject_forget C hLimits hC]
    rfl
  rw [← yonedaEquiv_degree_comp_pointedObjectsTarget]
  have h := simplicialObjectVertexEquiv_groupObjectsForget C hC
    ((loopGroupObject C hLimits).app (op ⦋0⦌) v)
  rw [hforget] at h
  exact congrArg (fun U : SimplicialObjectIn C ↦ SSet.yonedaEquiv (U.degree k)) h.symm

/-- A connected pointed object is an Eilenberg-MacLane object of degree `m + 1` if and only if the
terms of its loop group are Eilenberg-MacLane objects of degree `m`. -/
theorem ConnectivityAmbient.loopGroupObject_mem_eilenbergMacLaneGroupObjects_iff
    {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ)
    (v : (pointedObjects C : SSet.{u}) _⦋0⦌)
    (hv : connectedPointedObjectProperty C (HomotopyCategory.mk v.1)) :
    letI := hC.quasicategory
    ((loopGroupObject C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v).1 ∈
        (eilenbergMacLaneGroupObjects C m).obj (op ⦋0⦌) ↔ IsEilenbergMacLaneObject (m + 1) v.1 := by
  let := hC.quasicategory
  have hterm := yonedaEquiv_degree_loopGroupObject hC.hasZeroTruncationLimits
    hC.admitsFiniteColimits_op v
  rw [hC.isEilenbergMacLaneObject_succ_iff_cechUnderlyingGroupoid v.1 hv m,
    mem_eilenbergMacLaneGroupObjects_iff]
  constructor
  · rintro ⟨-, h⟩ k
    rw [← hterm]
    exact (isEilenbergMacLaneObject_iff.1 (h k)).2
  · intro h
    refine ⟨(mem_groupObjects_obj_zero_iff _).1 (Subtype.property _), fun k ↦
      isEilenbergMacLaneObject_iff.2 ⟨isFinal_of_mem_pointedObjects (Subtype.property _), ?_⟩⟩
    rw [hterm]
    exact h k

/-- The functor `EM_{m+1}(C) ⟶ Grp(EM_m(C)) ⊆ Grp(C_*)` which takes an Eilenberg-MacLane object of
degree `m + 1` to its loop group, with target the group objects of `C_*` whose terms are
Eilenberg-MacLane objects of degree `m`. -/
@[expose] def eilenbergMacLaneLoopGroup {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ) :
    (eilenbergMacLaneObjects C (m + 1) : SSet.{u}) ⟶ (eilenbergMacLaneGroupObjects C m : SSet.{u}) :=
  letI := hC.quasicategory
  Subcomplex.lift
    (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 1)) ≫
      loopGroupObject C hC.hasZeroTruncationLimits ≫ (groupObjects _).ι)
    (range_le_fullSubcategory_of_vertices _ _ fun v ↦
      (mem_fullSubcategory_obj_zero _ _).1
        ((hC.loopGroupObject_mem_eilenbergMacLaneGroupObjects_iff m
          ((Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 1))).app (op ⦋0⦌) v)
          (mem_eilenbergMacLaneObjects_iff.1 v.2).connectedPointedObjectProperty).2
            (mem_eilenbergMacLaneObjects_iff.1 v.2)))

/-- `eilenbergMacLaneLoopGroup` is the restriction of `loopGroupObject`. -/
@[reassoc]
theorem eilenbergMacLaneLoopGroup_ι {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ) :
    letI := hC.quasicategory
    eilenbergMacLaneLoopGroup hC m ≫ (eilenbergMacLaneGroupObjects C m).ι =
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 1)) ≫
        loopGroupObject C hC.hasZeroTruncationLimits ≫ (groupObjects _).ι :=
  Subcomplex.lift_ι _ _

/-- Eilenberg-MacLane objects of a fixed degree are closed under equivalences of pointed
objects. -/
private theorem isEilenbergMacLaneObject_of_iso {C : SSet.{u}} (hC : ConnectivityAmbient C) {m : ℕ}
    {x y : (pointedObjects C : SSet.{u}) _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hy : IsEilenbergMacLaneObject m y.1) : IsEilenbergMacLaneObject m x.1 := by
  let := hC.quasicategory
  have e' : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) x.1) ≅
      HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) y.1) :=
    (mapHomotopyCategory (pointedObjectsTarget C)).mapIso e
  obtain ⟨-, hT, hN⟩ := isEilenbergMacLaneObject_iff.1 hy
  exact isEilenbergMacLaneObject_iff.2 ⟨isFinal_of_mem_pointedObjects x.2,
    (isTruncatedObject_iff_of_iso e' _).2 hT,
    hC.isNConnectiveObject_of_retract e'.hom e'.inv e'.hom_inv_id hN⟩

/-- **HTT Lemmas 7.2.2.10 and 7.2.2.11.** The loop group functor is an equivalence from the
Eilenberg-MacLane objects of degree `m + 1` to the group objects of `C_*` whose terms are
Eilenberg-MacLane objects of degree `m`. -/
theorem ConnectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneLoopGroup {C : SSet.{u}}
    (hC : ConnectivityAmbient C)
    (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U)
    (m : ℕ) : SimplicialMap.IsCategoricalEquivalence (eilenbergMacLaneLoopGroup hC m) := by
  let := hC.quasicategory
  refine isCategoricalEquivalence_of_restrict_fullSubcategory
    (eilenbergMacLaneObjects_succ_le_connectedPointedObjects C m)
    (eilenbergMacLaneGroupObjects_le_groupObjects C m)
    (hC.isCategoricalEquivalence_loopGroupObject_connectedPointed hEffective) ?_ ?_ ?_
  · apply (cancel_mono (groupObjects _).ι).1
    exact eilenbergMacLaneLoopGroup_ι hC m
  · intro x y hx hy ⟨e⟩
    induction x using SSet.HomotopyCategory.rec with
    | mk a =>
      induction y using SSet.HomotopyCategory.rec with
      | mk b =>
        refine ⟨hx, fun k ↦ ?_⟩
        obtain ⟨e'⟩ := nonempty_iso_degree_of_iso e k
        exact isEilenbergMacLaneObject_of_iso hC e' (hy.2 k)
  · intro a ha
    exact (hC.loopGroupObject_mem_eilenbergMacLaneGroupObjects_iff m
      ((Subcomplex.homOfLE (connectedPointedObjects_le_pointedObjects C)).app (op ⦋0⦌) a)
      ((mem_fullSubcategory_obj_zero _ _).1 a.2)).1 ((mem_fullSubcategory_obj_zero _ _).2 ha)

end

end HigherToposTheory
