module

public import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
public import HigherToposTheory.Chapter4.DiagramSectionTransport
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import all HigherToposTheory.Chapter6.CechNerveFunctor
import all HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# The essential image of `EM_n(X)` under the Čech nerve (HTT Lemma 7.2.2.11(2))

Let `X` be an ∞-topos with a final object and let `n = m + 1 ≥ 1`. Write
`p : Fun(Δ¹, X) ⟶ X^{Δᵒᵖ}` for the functor that takes a morphism to the underlying groupoid of its
Čech nerve (`cechUnderlyingGroupoid`). [HTT Lemma 7.2.2.11(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=745)
(printed p. 727) states that the essential image of `p|EM_n(X)` coincides with the essential image
of the composition
```
Grp(EM_{n-1}(X)) ⊆ Grp(X_*) ⟶ Grp(X).
```
Here `Grp(EM_m(X)) ⊆ Grp(X_*)` is, as in HTT, the full subcategory of group objects of `X_*` whose
terms are Eilenberg-MacLane objects of degree `m` (`eilenbergMacLaneGroupObjects`), and
`Grp(X_*) ⟶ Grp(X)` is the forgetful functor `groupObjectsForget` of HTT Lemma 7.2.2.10. The
composition into `X^{Δᵒᵖ}` is `eilenbergMacLaneGroupObjectsForget`.

- `ConnectivityAmbient.exists_eilenbergMacLaneGroupObject_of_isEilenbergMacLaneObject`: the
  essential image of `p|EM_n(X)` is contained in that of `Grp(EM_{n-1}(X))`. This holds without
  further hypotheses.
- `ConnectivityAmbient.exists_isEilenbergMacLaneObject_of_isEffectiveGroupoid`: conversely, an
  object of `X^{Δᵒᵖ}` equivalent to the image of a group object of `EM_{n-1}(X)` whose underlying
  groupoid object is effective lies in the essential image of `p|EM_n(X)`.
- `ConnectivityAmbient.essImage_cechUnderlyingGroupoid_eilenbergMacLaneObjects`: the two essential
  images coincide, when every groupoid object is effective (HTT Theorem 6.1.0.6, Giraud's axiom
  (iv); the hypothesis `hEffective`). `IsInfinityTopos.essImage_cechUnderlyingGroupoid_eilenbergMacLaneObjects`
  is the same statement for an ∞-topos.

The proof follows HTT. By the proof of part (2) (`isEilenbergMacLaneObject_succ_iff_of_isCechNerveOf`),
a connected pointed object `g` lies in `EM_n(X)` if and only if the terms of its Čech nerve are
`(n - 1)`-truncated and `(n - 1)`-connective. These terms are the terms of `p(g)`. The functor
`Grp(X_*) ⟶ Grp(X)` is an equivalence (HTT Lemma 7.2.2.10) that takes a group object to the targets
of its terms, and part (1) identifies the effective group objects with the image of the connected
pointed objects.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Finite limits, evaluation, and essential surjectivity -/

/-- Every `ConnectivityAmbient` quasicategory admits finite limits. -/
theorem ConnectivityAmbient.admitsFiniteColimits_op {C : SSet.{u}} (hC : ConnectivityAmbient C) :
    AdmitsFiniteColimits C.op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram K p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- Evaluation `C^{Δᵒᵖ} ⟶ C` at the degree `k`. -/
@[expose] def simplicialObjectEvaluation (C : SSet.{u}) (k : ℕ) :
    simplicialObjectCategory C ⟶ C :=
  diagramEvaluation
    (SSet.const (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌))) :
      (Δ[0] : SSet.{u}) ⟶ (simplexCategoryNerve.{u}).op) C

/-- Evaluation at the degree `k` takes a simplicial object to its degree-`k` term. -/
theorem simplicialObjectEvaluation_app (C : SSet.{u}) (k : ℕ)
    (x : (simplicialObjectCategory C) _⦋0⦌) :
    (simplicialObjectEvaluation C k).app (op ⦋0⦌) x =
      SSet.yonedaEquiv ((simplicialObjectVertexEquiv C x).degree k) := by
  set U := simplicialObjectVertexEquiv C x
  have hx : x = functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op C U :=
    (simplicialObjectVertexEquiv C).injective
      (simplicialObjectVertexEquiv_functionSpaceVertexEquiv U).symm
  rw [hx]
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialObjectEvaluation, diagramEvaluation_vertex, Equiv.symm_apply_apply]
  apply SSet.yonedaEquiv.injective
  rw [SimplicialObjectIn.yonedaEquiv_degree]
  rfl

/-- Equivalent simplicial objects have equivalent terms. -/
theorem nonempty_iso_degree_of_iso {C : SSet.{u}} {x y : (simplicialObjectCategory C) _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) (k : ℕ) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C x).degree k)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C y).degree k))) := by
  have e' := (mapHomotopyCategory (simplicialObjectEvaluation C k)).mapIso e
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, simplicialObjectEvaluation_app,
    simplicialObjectEvaluation_app] at e'
  exact ⟨e'⟩

/-- A categorical equivalence of quasicategories is essentially surjective. -/
private theorem exists_iso_of_isCategoricalEquivalence {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {f : A ⟶ B} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (b : B _⦋0⦌) :
    ∃ a : A _⦋0⦌, Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk b) := by
  have := isEquivalence_hoFunctor_map_of_categoricalEquivalences hf.categoricalEquivalences
  obtain ⟨z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f)
    (HomotopyCategory.mk b)
  obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  refine ⟨a, ⟨?_⟩⟩
  rw [← mapHomotopyCategory_obj_mk]
  exact e

/-- An isomorphism in a full subcategory gives an isomorphism in the ambient quasicategory. -/
private theorem nonempty_iso_ι {B : SSet.{u}} (P : B.Subcomplex) {a b : (P : SSet.{u}) _⦋0⦌}
    (e : HomotopyCategory.mk a ≅ HomotopyCategory.mk b) :
    Nonempty (HomotopyCategory.mk (P.ι.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk (P.ι.app (op ⦋0⦌) b)) := by
  have e' := (mapHomotopyCategory P.ι).mapIso e
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk] at e'
  exact ⟨e'⟩

/-! ### Terms -/

/-- The source of a pointed object is final. -/
theorem isFinal_of_mem_pointedObjects {C : SSet.{u}} {x : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (hx : x ∈ (pointedObjects C).obj (op ⦋0⦌)) :
    IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) x) := by
  rw [pointedObjects_eq_fullSubcategory, mem_fullSubcategory_obj_zero,
    mapHomotopyCategory_obj_mk, stronglyFinal_iff_isFinal] at hx
  exact hx

/-- The degree-`k` term of a simplicial object `V.forget` is the value of `V` at `[k]`. -/
theorem AugmentedSimplicialObjectIn.yonedaEquiv_forget_degree {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) (k : ℕ) :
    SSet.yonedaEquiv (V.forget.degree k) = V.app (op ⦋0⦌) (augmentedSimplexVertex k) := by
  rw [AugmentedSimplicialObjectIn.forget_degree]
  rfl

/-- The degree-`k` term of `p(v)` is the degree-`k` term of the Čech nerve of `v`. -/
theorem yonedaEquiv_degree_cechUnderlyingGroupoid (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C)
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) (k : ℕ) :
    SSet.yonedaEquiv ((simplicialObjectVertexEquiv C
        ((cechUnderlyingGroupoid C hLimits).app (op ⦋0⦌) v)).degree k) =
      ((functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
        ((cechNerveFunctor C hLimits).app (op ⦋0⦌) v)).app (op ⦋0⦌) (augmentedSimplexVertex k) := by
  rw [cechUnderlyingGroupoid_vertex_eq, AugmentedSimplicialObjectIn.yonedaEquiv_forget_degree]

/-- The forgetful functor `Grp(C_*) ⟶ Grp(C)` postcomposes with the target functor. -/
theorem simplicialObjectVertexEquiv_groupObjectsForget (C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (H : (groupObjects (pointedObjects C) : SSet.{u}) _⦋0⦌) :
    simplicialObjectVertexEquiv C
        ((groupObjects C).ι.app (op ⦋0⦌) ((groupObjectsForget C hC).app (op ⦋0⦌) H)) =
      simplicialObjectVertexEquiv (pointedObjects C : SSet.{u})
          ((groupObjects (pointedObjects C)).ι.app (op ⦋0⦌) H) ≫ pointedObjectsTarget C := by
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) H) (groupObjectsForget_ι C hC)
  dsimp only at h
  change (groupObjects C).ι.app (op ⦋0⦌) ((groupObjectsForget C hC).app (op ⦋0⦌) H) = _ at h
  rw [h]
  exact simplicialObjectVertexEquiv_postcomp _ _

/-- The degree-`k` term of `U ≫ pointedObjectsTarget C` is the target of the degree-`k` term
of `U`. -/
theorem yonedaEquiv_degree_comp_pointedObjectsTarget {C : SSet.{u}}
    (U : SimplicialObjectIn (pointedObjects C : SSet.{u})) (k : ℕ) :
    SSet.yonedaEquiv (SimplicialObjectIn.degree (U ≫ pointedObjectsTarget C) k) =
      (arrowEndpoint C 1).app (op ⦋0⦌) (SSet.yonedaEquiv (U.degree k)).1 := by
  rw [simplicialObjectIn_degree_comp]
  rfl

/-! ### `Grp(EM_m(C)) ⊆ Grp(C_*)` -/

/-- The object property on `h((C_*)^{Δᵒᵖ})` selecting the group objects of `C_*` whose terms are
Eilenberg-MacLane objects of degree `m`. -/
@[expose] def eilenbergMacLaneGroupObjectProperty (C : SSet.{u}) (m : ℕ) :
    ObjectProperty (simplicialObjectCategory (pointedObjects C : SSet.{u})).HomotopyCategory :=
  fun X ↦ IsGroupObject (simplicialObjectVertexEquiv _ (HomotopyCategory.objEquiv X)) ∧
    ∀ k : ℕ, IsEilenbergMacLaneObject m
      (SSet.yonedaEquiv ((simplicialObjectVertexEquiv _ (HomotopyCategory.objEquiv X)).degree k)).1

/-- The full subcategory `Grp(EM_m(C)) ⊆ Grp(C_*)` of group objects of `C_*` whose terms are
Eilenberg-MacLane objects of degree `m` (HTT Lemma 7.2.2.11(2)). -/
@[expose] def eilenbergMacLaneGroupObjects (C : SSet.{u}) (m : ℕ) :
    (simplicialObjectCategory (pointedObjects C : SSet.{u})).Subcomplex :=
  fullSubcategory _ (eilenbergMacLaneGroupObjectProperty C m)

/-- The objects of `eilenbergMacLaneGroupObjects C m`. -/
theorem mem_eilenbergMacLaneGroupObjects_iff {C : SSet.{u}} {m : ℕ}
    (x : (simplicialObjectCategory (pointedObjects C : SSet.{u})) _⦋0⦌) :
    x ∈ (eilenbergMacLaneGroupObjects C m).obj (op ⦋0⦌) ↔
      IsGroupObject (simplicialObjectVertexEquiv _ x) ∧
        ∀ k : ℕ, IsEilenbergMacLaneObject m
          (SSet.yonedaEquiv ((simplicialObjectVertexEquiv _ x).degree k)).1 :=
  mem_fullSubcategory_obj_zero _ x

/-- `Grp(EM_m(C)) ⊆ Grp(C_*)`. -/
theorem eilenbergMacLaneGroupObjects_le_groupObjects (C : SSet.{u}) (m : ℕ) :
    eilenbergMacLaneGroupObjects C m ≤ groupObjects (pointedObjects C : SSet.{u}) := by
  rw [eilenbergMacLaneGroupObjects, groupObjects]
  intro d x hx
  rw [mem_fullSubcategory_obj] at hx ⊢
  exact fun v ↦ (hx v).1

/-- The composition `Grp(EM_m(C)) ⊆ Grp(C_*) ⟶ Grp(C) ⊆ C^{Δᵒᵖ}` of HTT Lemma 7.2.2.11(2). -/
@[expose] def eilenbergMacLaneGroupObjectsForget {C : SSet.{u}} (hC : ConnectivityAmbient C)
    (m : ℕ) : (eilenbergMacLaneGroupObjects C m : SSet.{u}) ⟶ simplicialObjectCategory C :=
  letI := hC.quasicategory
  Subcomplex.homOfLE (eilenbergMacLaneGroupObjects_le_groupObjects C m) ≫
    groupObjectsForget C hC.admitsFiniteColimits_op ≫ (groupObjects C).ι

/-! ### HTT Lemma 7.2.2.11(2) -/

/-- For a connected pointed object `v : t ⟶ x`, the object `v` is an Eilenberg-MacLane object of
degree `m + 1` if and only if every term of `p(v)` is `m`-truncated and `m`-connective. -/
theorem ConnectivityAmbient.isEilenbergMacLaneObject_succ_iff_cechUnderlyingGroupoid
    {C : SSet.{u}} (hC : ConnectivityAmbient C) (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hv : connectedPointedObjectProperty C (HomotopyCategory.mk v)) (m : ℕ) :
    letI := hC.quasicategory
    IsEilenbergMacLaneObject (m + 1) v ↔
      ∀ k : ℕ,
        IsTruncatedObject (m : ℤ) (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C
          ((cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v)).degree k)) ∧
        IsNConnectiveObject ((m : WithTop ℕ) : WithBot (WithTop ℕ))
          (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C
            ((cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v)).degree k)) := by
  let := hC.quasicategory
  have hg : IsEffectiveEpimorphism (arrowVertexEdge v) :=
    (hC.isEffectiveEpimorphism_pointed_iff_isConnectedObject hv.1 (arrowVertexEdge v)).2 hv.2
  have h := hC.isEilenbergMacLaneObject_succ_iff_of_isCechNerveOf hv.1 hg
    (isCechNerveOf_cechNerveFunctor C hC.hasZeroTruncationLimits v) m
  simp only [yonedaEquiv_degree_cechUnderlyingGroupoid]
  exact isEilenbergMacLaneObject_iff.trans
    ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff (arrowVertexEdge v)).symm.trans h)

/-- An Eilenberg-MacLane object of degree `m + 1` is a connected pointed object. -/
theorem IsEilenbergMacLaneObject.connectedPointedObjectProperty {C : SSet.{u}} {m : ℕ}
    {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (hv : IsEilenbergMacLaneObject (m + 1) v) :
    connectedPointedObjectProperty C (HomotopyCategory.mk v) := by
  obtain ⟨h0, -, h1⟩ := isEilenbergMacLaneObject_iff.1 hv
  refine ⟨h0, isConnectedObject_iff.2 (h1.mono ?_)⟩
  exact (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (Nat.le_add_left 1 m)) :
    (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ _)

/-- **HTT Lemma 7.2.2.11(2), first inclusion.** In a `ConnectivityAmbient` quasicategory `C` (in
particular, in an ∞-topos), the essential image of `p|EM_{m+1}(C)` is contained in the essential
image of `Grp(EM_m(C)) ⊆ Grp(C_*) ⟶ Grp(C)`: for every Eilenberg-MacLane object `v` of degree
`m + 1`, the group object `p(v)` is equivalent to the image of a group object of `EM_m(C)`. -/
theorem ConnectivityAmbient.exists_eilenbergMacLaneGroupObject_of_isEilenbergMacLaneObject
    {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ)
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) (hv : IsEilenbergMacLaneObject (m + 1) v) :
    letI := hC.quasicategory
    ∃ H : (eilenbergMacLaneGroupObjects C m : SSet.{u}) _⦋0⦌,
      Nonempty (HomotopyCategory.mk ((eilenbergMacLaneGroupObjectsForget hC m).app (op ⦋0⦌) H) ≅
        HomotopyCategory.mk ((cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v)) := by
  let := hC.quasicategory
  have hcp := hv.connectedPointedObjectProperty
  have hterms := (hC.isEilenbergMacLaneObject_succ_iff_cechUnderlyingGroupoid v hcp m).1 hv
  let P := (cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v
  have hP : P ∈ (groupObjects C).obj (op ⦋0⦌) := by
    have h := hC.isEffectiveGroupObject_cechUnderlyingGroupoid v hcp
    rw [mem_groupObjects_obj_zero_iff]
    exact ⟨h.1.isGroupoidObject, h.2⟩
  have hfin := hC.admitsFiniteColimits_op
  obtain ⟨H, ⟨e⟩⟩ := exists_iso_of_isCategoricalEquivalence
    (isCategoricalEquivalence_groupObjectsForget C hfin) ⟨P, hP⟩
  obtain ⟨e'⟩ := nonempty_iso_ι (groupObjects C) e
  have hH : (groupObjects (pointedObjects C)).ι.app (op ⦋0⦌) H ∈
      (eilenbergMacLaneGroupObjects C m).obj (op ⦋0⦌) := by
    rw [mem_eilenbergMacLaneGroupObjects_iff]
    refine ⟨(mem_groupObjects_obj_zero_iff _).1 H.2, fun k ↦ ?_⟩
    set T := SSet.yonedaEquiv ((simplicialObjectVertexEquiv (pointedObjects C : SSet.{u})
      ((groupObjects (pointedObjects C)).ι.app (op ⦋0⦌) H)).degree k)
    obtain ⟨ek⟩ := nonempty_iso_degree_of_iso e' k
    rw [simplicialObjectVertexEquiv_groupObjectsForget, yonedaEquiv_degree_comp_pointedObjectsTarget]
      at ek
    have hT0 : IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) T.1) :=
      isFinal_of_mem_pointedObjects T.2
    refine isEilenbergMacLaneObject_iff.2 ⟨hT0, (isTruncatedObject_iff_of_iso ek _).2 (hterms k).1,
      hC.isNConnectiveObject_of_retract ek.hom ek.inv ek.hom_inv_id (hterms k).2⟩
  refine ⟨⟨_, hH⟩, ⟨?_⟩⟩
  exact e'

/-- The image of a group object of `EM_m(C)` in `C^{Δᵒᵖ}` is a group object. -/
theorem ConnectivityAmbient.isGroupObject_eilenbergMacLaneGroupObjectsForget {C : SSet.{u}}
    (hC : ConnectivityAmbient C) (m : ℕ) (H : (eilenbergMacLaneGroupObjects C m : SSet.{u}) _⦋0⦌) :
    IsGroupObject (simplicialObjectVertexEquiv C
      ((eilenbergMacLaneGroupObjectsForget hC m).app (op ⦋0⦌) H)) := by
  let := hC.quasicategory
  exact (mem_groupObjects_obj_zero_iff _).1 ((groupObjectsForget C hC.admitsFiniteColimits_op).app
    (op ⦋0⦌) ((Subcomplex.homOfLE (eilenbergMacLaneGroupObjects_le_groupObjects C m)).app
      (op ⦋0⦌) H)).2

/-- **HTT Lemma 7.2.2.11(2), second inclusion, for effective group objects.** In a
`ConnectivityAmbient` quasicategory `C`, let `H` be a group object of `EM_m(C)` whose image `G` in
`Grp(C)` is effective. Then `G` is equivalent to `p(v)` for an Eilenberg-MacLane object `v` of degree
`m + 1`. -/
theorem ConnectivityAmbient.exists_isEilenbergMacLaneObject_of_isEffectiveGroupoid
    {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ)
    (H : (eilenbergMacLaneGroupObjects C m : SSet.{u}) _⦋0⦌)
    (hH : IsEffectiveGroupoid (simplicialObjectVertexEquiv C
      ((eilenbergMacLaneGroupObjectsForget hC m).app (op ⦋0⦌) H))) :
    letI := hC.quasicategory
    ∃ v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌, IsEilenbergMacLaneObject (m + 1) v ∧
      Nonempty (HomotopyCategory.mk
          ((cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v) ≅
        HomotopyCategory.mk ((eilenbergMacLaneGroupObjectsForget hC m).app (op ⦋0⦌) H)) := by
  let := hC.quasicategory
  have hfin := hC.admitsFiniteColimits_op
  let H' : (groupObjects (pointedObjects C) : SSet.{u}) _⦋0⦌ :=
    (Subcomplex.homOfLE (eilenbergMacLaneGroupObjects_le_groupObjects C m)).app (op ⦋0⦌) H
  have hG : (eilenbergMacLaneGroupObjectsForget hC m).app (op ⦋0⦌) H =
      (groupObjects C).ι.app (op ⦋0⦌) ((groupObjectsForget C hfin).app (op ⦋0⦌) H') := rfl
  have hGeff : (eilenbergMacLaneGroupObjectsForget hC m).app (op ⦋0⦌) H ∈
      (effectiveGroupObjects C).obj (op ⦋0⦌) := by
    rw [effectiveGroupObjects, mem_fullSubcategory_obj_zero]
    exact ⟨hH, (hC.isGroupObject_eilenbergMacLaneGroupObjectsForget m H).2⟩
  let : (connectedPointedObjects C : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory (connectedPointedObjectProperty C)
  let : (effectiveGroupObjects C : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory (effectiveGroupObjectProperty C)
  obtain ⟨w, ⟨e⟩⟩ := exists_iso_of_isCategoricalEquivalence
    hC.isCategoricalEquivalence_cechUnderlyingGroupoid_connectedPointed_effectiveGroupObjects
    ⟨_, hGeff⟩
  obtain ⟨e'⟩ := nonempty_iso_ι (effectiveGroupObjects C) e
  have hw : (effectiveGroupObjects C).ι.app (op ⦋0⦌)
      ((cechUnderlyingGroupoidConnectedPointed hC).app (op ⦋0⦌) w) =
      (cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) w.1 := rfl
  rw [hw] at e'
  have hwcp : connectedPointedObjectProperty C (HomotopyCategory.mk w.1) :=
    (mem_fullSubcategory_obj_zero _ _).1 w.2
  refine ⟨w.1, (hC.isEilenbergMacLaneObject_succ_iff_cechUnderlyingGroupoid w.1 hwcp m).2
    fun k ↦ ?_, ⟨e'⟩⟩
  obtain ⟨ek⟩ := nonempty_iso_degree_of_iso e' k
  change _ ≅ HomotopyCategory.mk (SSet.yonedaEquiv ((simplicialObjectVertexEquiv C
    ((eilenbergMacLaneGroupObjectsForget hC m).app (op ⦋0⦌) H)).degree k)) at ek
  rw [hG, simplicialObjectVertexEquiv_groupObjectsForget,
    yonedaEquiv_degree_comp_pointedObjectsTarget] at ek
  obtain ⟨-, hT, hCn⟩ := isEilenbergMacLaneObject_iff.1
    (((mem_eilenbergMacLaneGroupObjects_iff _).1 H.2).2 k)
  exact ⟨(isTruncatedObject_iff_of_iso ek _).2 hT,
    hC.isNConnectiveObject_of_retract ek.hom ek.inv ek.hom_inv_id hCn⟩

/-- **HTT Lemma 7.2.2.11(2).** Let `C` be a `ConnectivityAmbient` quasicategory (for instance an
∞-topos) in which every groupoid object is effective (HTT Theorem 6.1.0.6), and let `m : ℕ`. Then
the essential image of `p|EM_{m+1}(C)`, where `p = cechUnderlyingGroupoid`, coincides with the
essential image of the composition `Grp(EM_m(C)) ⊆ Grp(C_*) ⟶ Grp(C) ⊆ C^{Δᵒᵖ}`. -/
theorem ConnectivityAmbient.essImage_cechUnderlyingGroupoid_eilenbergMacLaneObjects
    {C : SSet.{u}} (hC : ConnectivityAmbient C)
    (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U)
    (m : ℕ) (y : (simplicialObjectCategory C) _⦋0⦌) :
    letI := hC.quasicategory
    (∃ v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌, IsEilenbergMacLaneObject (m + 1) v ∧
        Nonempty (HomotopyCategory.mk
          ((cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v) ≅
            HomotopyCategory.mk y)) ↔
      ∃ H : (eilenbergMacLaneGroupObjects C m : SSet.{u}) _⦋0⦌,
        Nonempty (HomotopyCategory.mk ((eilenbergMacLaneGroupObjectsForget hC m).app (op ⦋0⦌) H) ≅
          HomotopyCategory.mk y) := by
  let := hC.quasicategory
  constructor
  · rintro ⟨v, hv, ⟨e⟩⟩
    obtain ⟨H, ⟨e'⟩⟩ := hC.exists_eilenbergMacLaneGroupObject_of_isEilenbergMacLaneObject m v hv
    exact ⟨H, ⟨e' ≪≫ e⟩⟩
  · rintro ⟨H, ⟨e⟩⟩
    obtain ⟨v, hv, ⟨e'⟩⟩ := hC.exists_isEilenbergMacLaneObject_of_isEffectiveGroupoid m H
      (hEffective _ (hC.isGroupObject_eilenbergMacLaneGroupObjectsForget m H).1)
    exact ⟨v, hv, ⟨e' ≪≫ e⟩⟩

/-- **HTT Lemma 7.2.2.11(2), first inclusion, in an ∞-topos.** -/
theorem IsInfinityTopos.exists_eilenbergMacLaneGroupObject_of_isEilenbergMacLaneObject
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌) (hv : IsEilenbergMacLaneObject (m + 1) v) :
    letI := hX.connectivityAmbient.quasicategory
    ∃ H : (eilenbergMacLaneGroupObjects X m : SSet.{u + 1}) _⦋0⦌,
      Nonempty (HomotopyCategory.mk
          ((eilenbergMacLaneGroupObjectsForget hX.connectivityAmbient m).app (op ⦋0⦌) H) ≅
        HomotopyCategory.mk ((cechUnderlyingGroupoid X
          hX.connectivityAmbient.hasZeroTruncationLimits).app (op ⦋0⦌) v)) :=
  hX.connectivityAmbient.exists_eilenbergMacLaneGroupObject_of_isEilenbergMacLaneObject m v hv

/-- **HTT Lemma 7.2.2.11(2) in an ∞-topos**, with effectiveness of groupoid objects (HTT Theorem
6.1.0.6) as the hypothesis `hEffective`. -/
theorem IsInfinityTopos.essImage_cechUnderlyingGroupoid_eilenbergMacLaneObjects
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (m : ℕ) (y : (simplicialObjectCategory X) _⦋0⦌) :
    letI := hX.connectivityAmbient.quasicategory
    (∃ v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌, IsEilenbergMacLaneObject (m + 1) v ∧
        Nonempty (HomotopyCategory.mk ((cechUnderlyingGroupoid X
          hX.connectivityAmbient.hasZeroTruncationLimits).app (op ⦋0⦌) v) ≅
            HomotopyCategory.mk y)) ↔
      ∃ H : (eilenbergMacLaneGroupObjects X m : SSet.{u + 1}) _⦋0⦌,
        Nonempty (HomotopyCategory.mk
          ((eilenbergMacLaneGroupObjectsForget hX.connectivityAmbient m).app (op ⦋0⦌) H) ≅
            HomotopyCategory.mk y) :=
  hX.connectivityAmbient.essImage_cechUnderlyingGroupoid_eilenbergMacLaneObjects hEffective m y

end

end HigherToposTheory
