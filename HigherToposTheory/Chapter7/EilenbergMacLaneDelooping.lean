module

public import HigherToposTheory.Chapter7.EilenbergMacLaneGroupObjects
public import HigherToposTheory.Chapter7.GroupObjects
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import all HigherToposTheory.Chapter4.DiagramSectionTransport
import all HigherToposTheory.Chapter7.EilenbergMacLaneObjects

/-!
# Eilenberg-MacLane objects of degree `m + 1` are group objects of those of degree `m`

This is the inductive step in the proof of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) (April 9, 2017,
printed p. 728): Lemmas 7.2.2.10 and 7.2.2.11 give an equivalence
`EM_{m+1}(X) ≃ Grp(EM_m(X))` for an ∞-topos `X`.

- `loopGroupObject C : C_* ⟶ Grp(C_*)` takes a pointed object `1 ⟶ X` to its loop object `ΩX` with
  its group structure: the Čech nerve of `1 ⟶ X`, followed by the section `Grp(C) ⟶ Grp(C_*)` of
  Lemma 7.2.2.10. Its value in degree `1` is the loop functor `loopObject C : C_* ⟶ C_*`.
- `eilenbergMacLaneToGroupObjects hC m : EM_{m+1}(C) ⟶ Grp(EM_m(C))` is the restriction of
  `loopGroupObject` (`eilenbergMacLaneToGroupObjects_ι`). Here `Grp(EM_m(C))` consists of the group
  objects of the ∞-category `EM_m(C)`. Its value in degree `1` is the loop object
  (`eilenbergMacLaneToGroupObjects_evaluation`).
- `ConnectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects` and
  `IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects`: this functor is a
  categorical equivalence if every groupoid object is effective (HTT Theorem 6.1.0.6).
- `isIso_groupObjectsEilenbergMacLaneComparison`: `Grp(EM_m(C))` is isomorphic to the full
  subcategory `eilenbergMacLaneGroupObjects C m` of `Grp(C_*)` used for Lemma 7.2.2.11 (2). By
  Corollary 7.2.2.6 a simplicial object of `EM_m(C)` is a group object there if and only if it is
  one of `C_*` (`ConnectivityAmbient.isGroupObject_eilenbergMacLaneObjects_iff`).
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

/-- `Ωⁿ : C_* ⟶ C_*`. On `EM_n(C)` this is `π_n`: the value is an object of `EM_0(C)`. -/
@[expose] def iteratedLoopObject (C : SSet.{u}) [C.Quasicategory]
    (hL : GroupoidResolution.HasZeroTruncationLimits C) (n : ℕ) :
    (pointedObjects C : SSet.{u}) ⟶ (pointedObjects C : SSet.{u}) :=
  Nat.rec (𝟙 _) (fun _ F ↦ loopObject C hL ≫ F) n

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
    (eilenbergMacLaneObjects C (m + 1) : SSet.{u}) ⟶
      (eilenbergMacLaneGroupObjects C m : SSet.{u}) :=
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

/-! ### Group objects of `EM_m(C)` -/

/-- The arrow category `Fun(Δ¹, C)` admits finite products. -/
private theorem admitsFiniteProducts_arrow {C : SSet.{u}} (hC : ConnectivityAmbient C) :
    AdmitsFiniteProducts ((ihom (Δ[1] : SSet.{u})).obj C) := by
  let := hC.quasicategory
  intro A _ p
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨q, hq, -, -, hlim⟩ := Chapter5.ArrowLimits.exists_pointwiseLimitDiagram_arrow
    (fun r ↦ hC.exists_isLimitDiagram _ r) p
  exact ⟨q, hq, hlim⟩

/-- A simplicial object of `C_*` is a group object of `C_*` if and only if it is one of
`Fun(Δ¹, C)`. -/
private theorem isGroupObject_pointedObjects_iff {C : SSet.{u}} (hC : ConnectivityAmbient C)
    (V : SimplicialObjectIn (pointedObjects C : SSet.{u})) :
    IsGroupObject V ↔ IsGroupObject (V ≫ (pointedObjects C).ι) := by
  let := hC.quasicategory
  have key : ∀ S : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex, S = fullSubcategory _ (fun x ↦
      IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) (HomotopyCategory.objEquiv x))) →
      ∀ V : SimplicialObjectIn (S : SSet.{u}), IsGroupObject V ↔ IsGroupObject (V ≫ S.ι) := by
    rintro _ rfl V
    refine isGroupObject_fullSubcategory_iff_of_admitsFiniteProducts
      (admitsFiniteProducts_arrow hC) (fun A _ q hq hr ↦ ?_) V
    have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
    refine (isTruncatedObject_neg_two_iff_isFinal _).1
      ((hC.isLimitDiagram_comp_arrowEndpoint hq 0).isTruncatedObject fun v ↦ ?_)
    exact (isTruncatedObject_neg_two_iff_isFinal _).2
      ((mem_fullSubcategory_obj_zero _ _).1 (hr _ ⟨v, rfl⟩))
  refine key _ ?_ V
  rw [pointedObjects_eq_fullSubcategory]
  congr 1
  funext x
  exact propext (stronglyFinal_iff_isFinal _)

/-- **HTT Corollary 7.2.2.6 for `EM_m(C) ⊆ C_*`.** A simplicial object of `EM_m(C)` is a group
object of `EM_m(C)` if and only if it is a group object of `C_*`. -/
theorem ConnectivityAmbient.isGroupObject_eilenbergMacLaneObjects_iff {C : SSet.{u}}
    (hC : ConnectivityAmbient C) (m : ℕ)
    (U : SimplicialObjectIn (eilenbergMacLaneObjects C m : SSet.{u})) :
    IsGroupObject U ↔
      IsGroupObject (U ≫ Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects m)) := by
  let := hC.quasicategory
  rw [isGroupObject_pointedObjects_iff hC, Category.assoc]
  refine isGroupObject_fullSubcategory_iff_of_admitsFiniteProducts
    (admitsFiniteProducts_arrow hC) (fun A _ q hq hr ↦ ?_) U
  exact hC.isEilenbergMacLaneObject_of_isProductDiagram hq fun a ↦
    (mem_fullSubcategory_obj_zero _ _).1 (hr _ ⟨discreteVertex a, rfl⟩)

/-- A functor `F : Z ⟶ C^{Δᵒᵖ}` whose values have all their terms in a full subcategory `P ⊆ C`
takes `Δᵒᵖ ⊗ Z` into `P`. -/
private theorem range_uncurry_le_fullSubcategory {Z C : SSet.{u}}
    {P : ObjectProperty C.HomotopyCategory} (F : Z ⟶ simplicialObjectCategory C)
    (hF : ∀ (z : Z _⦋0⦌) (k : ℕ), P (HomotopyCategory.mk (SSet.yonedaEquiv
      ((simplicialObjectVertexEquiv C (F.app (op ⦋0⦌) z)).degree k)))) :
    Subcomplex.range (MonoidalClosed.uncurry F) ≤ fullSubcategory C P := by
  refine range_le_fullSubcategory_of_vertices _ _ ?_
  rintro ⟨a, z⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌)) = a := by
    refine ⟨(AsSmall.down.obj (nerveEquiv (SSet.opObjEquiv a))).len, ?_⟩
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  have h := hF z k
  rw [SimplicialObjectIn.yonedaEquiv_degree] at h
  convert h using 2
  have hz : SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) z) = SSet.yonedaEquiv.symm z ≫ F := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  dsimp only [simplicialObjectVertexEquiv, Equiv.coe_fn_mk]
  rw [hz, MonoidalClosed.uncurry_natural_left]
  have hpt (t : (Δ[0] : SSet.{u}) _⦋0⦌) : (SSet.yonedaEquiv.symm z).app (op ⦋0⦌) t = z := by
    obtain rfl : t = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
      stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    exact SSet.yonedaEquiv.apply_symm_apply z
  exact (congrArg (fun w ↦ (MonoidalClosed.uncurry F).app (op ⦋0⦌)
    (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌)), w)) (hpt _)).symm

/-- The comparison `Grp(EM_m(C)) ⟶ Grp(C_*)`, with values in the group objects of `C_*` whose terms
are Eilenberg-MacLane objects of degree `m`. -/
def groupObjectsEilenbergMacLaneComparison {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ) :
    (groupObjects (eilenbergMacLaneObjects C m : SSet.{u}) : SSet.{u}) ⟶
      (eilenbergMacLaneGroupObjects C m : SSet.{u}) :=
  Subcomplex.lift ((groupObjects _).ι ≫ (ihom (simplexCategoryNerve.{u}).op).map
      (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects m)))
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      refine (mem_fullSubcategory_obj_zero _ _).1 ((mem_eilenbergMacLaneGroupObjects_iff _).2 ?_)
      let j := Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := C) m)
      have h := simplicialObjectVertexEquiv_ihom_map j x.1
      change IsGroupObject (simplicialObjectVertexEquiv (pointedObjects C : SSet.{u})
        (((ihom (simplexCategoryNerve.{u}).op).map j).app (op ⦋0⦌) x.1)) ∧ ∀ k : ℕ,
          IsEilenbergMacLaneObject m (SSet.yonedaEquiv ((simplicialObjectVertexEquiv
            (pointedObjects C : SSet.{u})
              (((ihom (simplexCategoryNerve.{u}).op).map j).app (op ⦋0⦌) x.1)).degree k)).1
      rw [h]
      refine ⟨(hC.isGroupObject_eilenbergMacLaneObjects_iff m _).1
        ((mem_groupObjects_obj_zero_iff _).1 x.2), fun k ↦ ?_⟩
      rw [SimplicialObjectIn.degree_comp, SSet.yonedaEquiv_comp]
      exact mem_eilenbergMacLaneObjects_iff.1
        (SSet.yonedaEquiv ((simplicialObjectVertexEquiv _ x.1).degree k)).2)

/-- The comparison is postcomposition with the inclusion `EM_m(C) ⊆ C_*`. -/
@[reassoc]
theorem groupObjectsEilenbergMacLaneComparison_ι {C : SSet.{u}} (hC : ConnectivityAmbient C)
    (m : ℕ) :
    groupObjectsEilenbergMacLaneComparison hC m ≫ (eilenbergMacLaneGroupObjects C m).ι =
      (groupObjects _).ι ≫ (ihom (simplexCategoryNerve.{u}).op).map
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects m)) :=
  Subcomplex.lift_ι _ _

/-- `Grp(EM_m(C))` is isomorphic to the full subcategory of `Grp(C_*)` of group objects whose terms
are Eilenberg-MacLane objects of degree `m`. -/
theorem isIso_groupObjectsEilenbergMacLaneComparison {C : SSet.{u}} (hC : ConnectivityAmbient C)
    (m : ℕ) :
    IsIso (groupObjectsEilenbergMacLaneComparison hC m) := by
  let j := Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := C) m)
  let K := (simplexCategoryNerve.{u}).op
  have hj : Mono ((ihom K).map j) := Functor.map_mono _ _
  let F : (eilenbergMacLaneGroupObjects C m : SSet.{u}) ⟶
      simplicialObjectCategory ((ihom (Δ[1] : SSet.{u})).obj C) :=
    (eilenbergMacLaneGroupObjects C m).ι ≫ (ihom K).map (pointedObjects C).ι
  have hF : Subcomplex.range (MonoidalClosed.uncurry F) ≤ eilenbergMacLaneObjects C m := by
    refine range_uncurry_le_fullSubcategory F fun z k ↦ ?_
    change IsEilenbergMacLaneObject m (SSet.yonedaEquiv ((simplicialObjectVertexEquiv _
      (((ihom K).map (pointedObjects C).ι).app (op ⦋0⦌) z.1)).degree k))
    rw [simplicialObjectVertexEquiv_ihom_map, SimplicialObjectIn.degree_comp, SSet.yonedaEquiv_comp]
    exact ((mem_eilenbergMacLaneGroupObjects_iff _).1 z.2).2 k
  let G : (eilenbergMacLaneGroupObjects C m : SSet.{u}) ⟶
      simplicialObjectCategory (eilenbergMacLaneObjects C m : SSet.{u}) :=
    MonoidalClosed.curry (Subcomplex.lift _ hF)
  have hG : G ≫ (ihom K).map j = (eilenbergMacLaneGroupObjects C m).ι := by
    have : Mono ((ihom K).map (pointedObjects C).ι) := Functor.map_mono _ _
    apply (cancel_mono ((ihom K).map (pointedObjects C).ι)).1
    rw [Category.assoc, ← Functor.map_comp]
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry (G ≫ (ihom K).map (eilenbergMacLaneObjects C m).ι) = _
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι]
  let L : (eilenbergMacLaneGroupObjects C m : SSet.{u}) ⟶
      (groupObjects (eilenbergMacLaneObjects C m : SSet.{u}) : SSet.{u}) :=
    Subcomplex.lift G (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
      change IsGroupObject (simplicialObjectVertexEquiv _ (G.app (op ⦋0⦌) z))
      rw [hC.isGroupObject_eilenbergMacLaneObjects_iff, ← simplicialObjectVertexEquiv_ihom_map]
      change IsGroupObject (simplicialObjectVertexEquiv _ ((G ≫ (ihom K).map j).app (op ⦋0⦌) z))
      rw [hG]
      exact ((mem_eilenbergMacLaneGroupObjects_iff _).1 z.2).1)
  have hL : L ≫ groupObjectsEilenbergMacLaneComparison hC m = 𝟙 _ := by
    apply (cancel_mono (eilenbergMacLaneGroupObjects C m).ι).1
    rw [Category.assoc, groupObjectsEilenbergMacLaneComparison_ι, Category.id_comp,
      ← Category.assoc, show L ≫ (groupObjects _).ι = G from Subcomplex.lift_ι _ _]
    exact hG
  have hmono : Mono (groupObjectsEilenbergMacLaneComparison hC m) := by
    have h : Mono (groupObjectsEilenbergMacLaneComparison hC m ≫
        (eilenbergMacLaneGroupObjects C m).ι) := by
      rw [groupObjectsEilenbergMacLaneComparison_ι]
      exact mono_comp _ _
    exact mono_of_mono _ (eilenbergMacLaneGroupObjects C m).ι
  exact ⟨L, by rw [← cancel_mono (groupObjectsEilenbergMacLaneComparison hC m), Category.assoc,
    hL, Category.comp_id, Category.id_comp], hL⟩

/-- The functor `EM_{m+1}(C) ⟶ Grp(EM_m(C))` which takes an Eilenberg-MacLane object `1 ⟶ X` of
degree `m + 1` to its loop object, a group object of the Eilenberg-MacLane objects of degree `m`. -/
def eilenbergMacLaneToGroupObjects {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ) :
    (eilenbergMacLaneObjects C (m + 1) : SSet.{u}) ⟶
      (groupObjects (eilenbergMacLaneObjects C m : SSet.{u}) : SSet.{u}) :=
  letI := isIso_groupObjectsEilenbergMacLaneComparison hC m
  eilenbergMacLaneLoopGroup hC m ≫ inv (groupObjectsEilenbergMacLaneComparison hC m)

/-- The group object of `EM_m(C)` given by `eilenbergMacLaneToGroupObjects` is, as a simplicial
object of `C_*`, the loop group. This equation determines the functor. -/
theorem eilenbergMacLaneToGroupObjects_ι {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ) :
    letI := hC.quasicategory
    eilenbergMacLaneToGroupObjects hC m ≫ (groupObjects _).ι ≫
        (ihom (simplexCategoryNerve.{u}).op).map
          (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects m)) =
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 1)) ≫
        loopGroupObject C hC.hasZeroTruncationLimits ≫ (groupObjects _).ι := by
  have := isIso_groupObjectsEilenbergMacLaneComparison hC m
  rw [← groupObjectsEilenbergMacLaneComparison_ι hC, eilenbergMacLaneToGroupObjects,
    Category.assoc, IsIso.inv_hom_id_assoc, eilenbergMacLaneLoopGroup_ι]

/-- **HTT Lemmas 7.2.2.10 and 7.2.2.11**, the inductive step of **HTT Proposition 7.2.2.12**: the
loop functor is an equivalence `EM_{m+1}(C) ≃ Grp(EM_m(C))`. -/
theorem ConnectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects
    {C : SSet.{u}} (hC : ConnectivityAmbient C)
    (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U)
    (m : ℕ) : SimplicialMap.IsCategoricalEquivalence (eilenbergMacLaneToGroupObjects hC m) := by
  have := isIso_groupObjectsEilenbergMacLaneComparison hC m
  exact (hC.isCategoricalEquivalence_eilenbergMacLaneLoopGroup hEffective m).comp
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

/-- The value in degree `1` of the group object of `1 ⟶ X` is the loop object `ΩX`. -/
theorem eilenbergMacLaneToGroupObjects_evaluation {C : SSet.{u}} (hC : ConnectivityAmbient C)
    (m : ℕ) :
    letI := hC.quasicategory
    eilenbergMacLaneToGroupObjects hC m ≫ (groupObjects _).ι ≫ simplicialObjectEvaluation _ 1 ≫
        Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects m) =
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 1)) ≫
        loopObject C hC.hasZeroTruncationLimits := by
  rw [simplicialObjectEvaluation, diagramEvaluation_naturality, loopObject,
    ← Category.assoc (groupObjects _).ι, ← Category.assoc, eilenbergMacLaneToGroupObjects_ι]
  simp only [Category.assoc]
  rfl

/-- The inductive step of **HTT Proposition 7.2.2.12** in an ∞-topos, with effectiveness of
groupoid objects (HTT Theorem 6.1.0.6) as the hypothesis `hEffective`. -/
theorem IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (m : ℕ) : SimplicialMap.IsCategoricalEquivalence
      (eilenbergMacLaneToGroupObjects hX.connectivityAmbient m) :=
  hX.connectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects hEffective m

end

end HigherToposTheory
