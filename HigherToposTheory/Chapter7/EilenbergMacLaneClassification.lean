module

public import HigherToposTheory.Chapter7.EilenbergMacLaneDelooping
public import HigherToposTheory.Chapter7.NerveGroupObjects
public import HigherToposTheory.Chapter7.NervePointedObjects
public import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
import HigherToposTheory.Chapter6.InverseImageFunctors
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import all HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter4.DiagramSectionTransport
import all HigherToposTheory.Chapter7.EilenbergMacLaneObjects
import all HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Eilenberg-MacLane objects and group objects of the category of discrete objects

Let `X` be an ∞-topos and `Disc X` the ordinary category of its discrete objects (HTT Notation
5.5.6.2). [HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) (April
9, 2017, printed p. 728) says that `EM_n(X)` is equivalent to the nerve of the category of pointed
objects of `Disc X` for `n = 0`, of group objects for `n = 1`, and of commutative group objects for
`n ≥ 2`. This file constructs these equivalences by loop functors.

* `eilenbergMacLaneLoopUnderlying hC n : EM_n(C) ⟶ N(Disc C)` takes `1 ⟶ X` to the `n`-fold loop
  object `ΩⁿX`. It is the restriction of `iteratedLoopObject`
  (`eilenbergMacLaneLoopDiscrete_ι`, `eilenbergMacLaneLoopDiscrete_comp`).
* `eilenbergMacLaneZeroToNerve hC : EM_0(C) ⟶ N(Disc(C)_*)`,
  `eilenbergMacLaneOneToGrp hC : EM_1(C) ⟶ N(Grp(Disc C))` and
  `eilenbergMacLaneToCommGrp hC _ n : EM_{n+2}(C) ⟶ N(CommGrp(Disc C))` lift this functor along
  the functors which forget the base point or the group structure
  (`eilenbergMacLaneZeroToNerve_forget`, `areHomotopic_eilenbergMacLaneOneToGrp_forget`,
  `areHomotopic_eilenbergMacLaneToCommGrp_forget`).
* They are categorical equivalences for an ∞-topos
  (`IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneZeroToNerve`,
  `IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneOneToGrp`,
  `IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneToCommGrp`). More generally `C` may be
  any ∞-category with `ConnectivityAmbient C` in which groupoid objects are effective.

The proof is by induction on `n`. One has `EM_0(C) ≅ (τ≤0 C)_*` and `EM_{n+1}(C) ≃ Grp(EM_n(C))`.
Lemma 7.2.2.10 gives `Grp(EM_0(C)) ≃ Grp(τ≤0 C) ≃ Grp(N(Disc C)) ≃ N(Grp(Disc C))`, and the
Eckmann–Hilton argument gives `Grp(N(Grp D)) ≃ N(CommGrp D)` and `Grp(N(CommGrp D)) ≃ N(CommGrp D)`.

HTT describes the equivalences by the homotopy groups `πₙ` of Definition 6.5.1.1. Here they are
described by `Ωⁿ`. The two are compared, with their base points, in
`HigherToposTheory.Chapter7.HomotopyGroupBasePoint`, and their group structures for `n ≥ 2` in
`HigherToposTheory.Chapter7.HomotopyGroupCommGrp`.

The category `Disc C` has finite products
(`ConnectivityAmbient.hasFiniteProducts_discreteObjectsCategory`). They are a parameter
`[CartesianMonoidalCategory (discreteObjectsCategory C)]`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The loop functor on Eilenberg-MacLane objects -/

/-- The Eilenberg-MacLane objects of degree `n` of an ∞-category form an ∞-category. -/
theorem quasicategory_eilenbergMacLaneObjects (C : SSet.{u}) [C.Quasicategory] (n : ℕ) :
    (eilenbergMacLaneObjects C n : SSet.{u}).Quasicategory :=
  fullSubcategory_quasicategory _

/-- The two forms of the evaluation `C^{Δᵒᵖ} ⟶ C` in degree `k` agree. -/
theorem simplicialObjectEvaluation_eq_evalAtDegree (C : SSet.{u}) (k : ℕ) :
    simplicialObjectEvaluation C k = evalAtDegree C k := by
  rw [simplicialObjectEvaluation, diagramEvaluation,
    LeanFormalizations.Quasicategories.pointCotensorNatIso_hom_app]
  change (MonoidalClosed.pre _).app C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C = _
  rw [comp_evalAtVertex, MonoidalClosed.uncurry_pre, lift_whiskerRight_assoc, SSet.const_comp]
  rfl

/-- The loop functor `Ω : EM_{m+1}(C) ⟶ EM_m(C)`. -/
def eilenbergMacLaneLoop {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ) :
    (eilenbergMacLaneObjects C (m + 1) : SSet.{u}) ⟶ (eilenbergMacLaneObjects C m : SSet.{u}) :=
  eilenbergMacLaneToGroupObjects hC m ≫ groupObjectsUnderlying _

/-- `eilenbergMacLaneLoop` is the restriction of `loopObject`. -/
@[reassoc]
theorem eilenbergMacLaneLoop_ι {C : SSet.{u}} (hC : ConnectivityAmbient C) (m : ℕ) :
    letI := hC.quasicategory
    eilenbergMacLaneLoop hC m ≫ Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects m) =
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 1)) ≫
        loopObject C hC.hasZeroTruncationLimits := by
  rw [← eilenbergMacLaneToGroupObjects_evaluation hC, eilenbergMacLaneLoop, groupObjectsUnderlying,
    simplicialObjectEvaluation_eq_evalAtDegree]
  simp only [Category.assoc]

/-- The iterated loop functor `Ωⁿ : EM_n(C) ⟶ EM_0(C)`. -/
def eilenbergMacLaneIteratedLoop {C : SSet.{u}} (hC : ConnectivityAmbient C) : (n : ℕ) →
    ((eilenbergMacLaneObjects C n : SSet.{u}) ⟶ (eilenbergMacLaneObjects C 0 : SSet.{u})) :=
  Nat.rec (𝟙 _) fun m F ↦ eilenbergMacLaneLoop hC m ≫ F

/-- `eilenbergMacLaneIteratedLoop` is the restriction of `iteratedLoopObject`. -/
theorem eilenbergMacLaneIteratedLoop_ι {C : SSet.{u}} (hC : ConnectivityAmbient C) (n : ℕ) :
    letI := hC.quasicategory
    eilenbergMacLaneIteratedLoop hC n ≫
        Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 0) =
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects n) ≫
        iteratedLoopObject C hC.hasZeroTruncationLimits n := by
  have := hC.quasicategory
  induction n with
  | zero => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ m ih =>
    change (eilenbergMacLaneLoop hC m ≫ eilenbergMacLaneIteratedLoop hC m) ≫ _ =
      _ ≫ loopObject C _ ≫ iteratedLoopObject C _ m
    rw [Category.assoc, ih, eilenbergMacLaneLoop_ι_assoc]

/-! ### Eilenberg-MacLane objects of degree `0` -/

section DegreeZero

variable {C : SSet.{u}}

/-- An object of `τ≤k C` is final if and only if it is final in `C`. -/
private theorem isFinal_truncatedObjects_iff (hC : ConnectivityAmbient C) {k : ℤ} (hk : -2 ≤ k)
    (x : (truncatedObjects k C : SSet.{u}) _⦋0⦌) : IsFinal (truncatedObjects k C : SSet.{u}) x ↔
      IsFinal C x.1 := by
  have := hC.quasicategory
  have : (truncatedObjects k C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hi := isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty k C)
  refine ⟨fun hx ↦ ?_, fun hx ↦ isFinal_of_isFullyFaithful hi hx⟩
  obtain ⟨t, ht⟩ := hC.exists_isFinal
  let t' : (truncatedObjects k C : SSet.{u}) _⦋0⦌ := ⟨t, (mem_fullSubcategory_obj_zero _ _).2
    (((isTruncatedObject_neg_two_iff_isFinal _).2 ht).mono hk)⟩
  have ht' : IsFinal (truncatedObjects k C : SSet.{u}) t' := isFinal_of_isFullyFaithful hi ht
  obtain ⟨h₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hx).isTerminal_homotopyCategory
  obtain ⟨h₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht').isTerminal_homotopyCategory
  exact isFinal_of_nonempty_iso ht
    ⟨(mapHomotopyCategory (truncatedObjects k C).ι).mapIso (h₂.uniqueUpToIso h₁)⟩

/-- A pointed object is an Eilenberg-MacLane object of degree `0` if and only if it is discrete. -/
theorem ConnectivityAmbient.isEilenbergMacLaneObject_zero_iff (hC : ConnectivityAmbient C)
    {p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} :
    IsEilenbergMacLaneObject 0 p ↔ IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) p) ∧
      IsTruncatedObject 0 ((arrowEndpoint C 1).app (op ⦋0⦌) p) := by
  have := hC.quasicategory
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, ?_⟩⟩
  obtain ⟨f⟩ := exists_edge_to_isFinal h.1 ((arrowEndpoint C 1).app (op ⦋0⦌) p)
  refine (isNConnectiveObject_iff h.1 f).2 ((isNConnective_zero_iff f).2 ?_)
  refine hC.isEffectiveEpimorphism_of_split (s := arrowVertexEdge p) ?_
  obtain ⟨ht⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 h.1).isTerminal_homotopyCategory
  exact ht.hom_ext _ _

private theorem range_uncurry_eilenbergMacLaneObjects_zero_le (hC : ConnectivityAmbient C) :
    Subcomplex.range (MonoidalClosed.uncurry (eilenbergMacLaneObjects C 0).ι) ≤
      truncatedObjects 0 C := by
  have := hC.quasicategory
  refine range_le_fullSubcategory_of_vertices _ _ ?_
  rintro ⟨a, z⟩
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2,
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) = a :=
    ⟨stdSimplex.obj₀Equiv a, stdSimplex.obj₀Equiv.injective (by simp; rfl)⟩
  have hz := (mem_eilenbergMacLaneObjects_iff (C := C)).1 z.2
  have h := ConcreteCategory.congr_hom (congr_app (comp_evalAtVertex
    (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
      (eilenbergMacLaneObjects C 0).ι) (op ⦋0⦌)) z
  change IsTruncatedObject 0 _
  refine (congrArg (IsTruncatedObject 0) h).mp ?_
  match i with
  | 0 => exact ((isTruncatedObject_neg_two_iff_isFinal _).2 hz.1).mono (by norm_num)
  | 1 => exact hz.2.1

/-- The underlying functor of `eilenbergMacLaneZeroToPointed`. -/
private def eilenbergMacLaneZeroLift (hC : ConnectivityAmbient C) :
    (eilenbergMacLaneObjects C 0 : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj (truncatedObjects 0 C : SSet.{u}) :=
  MonoidalClosed.curry (Subcomplex.lift _ (range_uncurry_eilenbergMacLaneObjects_zero_le hC))

private theorem eilenbergMacLaneZeroLift_comp (hC : ConnectivityAmbient C) :
    eilenbergMacLaneZeroLift hC ≫ (ihom (Δ[1] : SSet.{u})).map (truncatedObjects 0 C).ι =
      (eilenbergMacLaneObjects C 0).ι := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, eilenbergMacLaneZeroLift, MonoidalClosed.uncurry_curry,
    Subcomplex.lift_ι]

private theorem range_eilenbergMacLaneZeroLift_le (hC : ConnectivityAmbient C) :
    Subcomplex.range (eilenbergMacLaneZeroLift hC) ≤
      pointedObjects (truncatedObjects 0 C : SSet.{u}) := by
  rw [pointedObjects_eq_fullSubcategory]
  refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ (stronglyFinal_iff_isFinal _).2 ?_
  refine (isFinal_truncatedObjects_iff hC (by norm_num) _).2 ?_
  have h : (eilenbergMacLaneZeroLift hC ≫ arrowEndpoint _ 0) ≫ (truncatedObjects 0 C).ι =
      (eilenbergMacLaneObjects C 0).ι ≫ arrowEndpoint C 0 := by
    rw [← eilenbergMacLaneZeroLift_comp hC, Category.assoc, Category.assoc,
      LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]
  have h' := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) z
  exact (congrArg (IsFinal C) h').mpr ((mem_eilenbergMacLaneObjects_iff (C := C)).1 z.2).1

/-- The functor `EM_0(C) ⟶ (τ≤0 C)_*`: an Eilenberg-MacLane object of degree `0` is a pointed
object of the ∞-category of discrete objects. -/
def eilenbergMacLaneZeroToPointed (hC : ConnectivityAmbient C) :
    (eilenbergMacLaneObjects C 0 : SSet.{u}) ⟶
      (pointedObjects (truncatedObjects 0 C : SSet.{u}) : SSet.{u}) :=
  Subcomplex.lift _ (range_eilenbergMacLaneZeroLift_le hC)

/-- `eilenbergMacLaneZeroToPointed` does not change the underlying arrow of `C`. -/
theorem eilenbergMacLaneZeroToPointed_ι (hC : ConnectivityAmbient C) :
    eilenbergMacLaneZeroToPointed hC ≫ (pointedObjects _).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (truncatedObjects 0 C).ι =
      (eilenbergMacLaneObjects C 0).ι := by
  rw [← eilenbergMacLaneZeroLift_comp hC, ← Category.assoc]
  congr 1

/-- `EM_0(C)` is isomorphic to the ∞-category of pointed objects of `τ≤0 C`. -/
theorem isIso_eilenbergMacLaneZeroToPointed (hC : ConnectivityAmbient C) :
    IsIso (eilenbergMacLaneZeroToPointed hC) := by
  let T : SSet.{u} := truncatedObjects 0 C
  let k : (pointedObjects T : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    (pointedObjects T).ι ≫ (ihom (Δ[1] : SSet.{u})).map (truncatedObjects 0 C).ι
  have hk : Subcomplex.range k ≤ eilenbergMacLaneObjects C 0 := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    have h (i : Fin 2) : (arrowEndpoint C i).app (op ⦋0⦌) (k.app (op ⦋0⦌) z) =
        ((arrowEndpoint T i).app (op ⦋0⦌) z.1).1 :=
      ConcreteCategory.congr_hom (congr_app
        (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp i (truncatedObjects 0 C).ι)
          (op ⦋0⦌)) z.1
    refine hC.isEilenbergMacLaneObject_zero_iff.2 ⟨?_, ?_⟩
    · refine (congrArg (IsFinal C) (h 0)).mpr ?_
      exact (isFinal_truncatedObjects_iff hC (by norm_num) _).1
        (isFinal_source_of_mem_pointedObjects z.2)
    · refine (congrArg (IsTruncatedObject 0) (h 1)).mpr ?_
      exact (mem_fullSubcategory_obj_zero _ _).1 ((arrowEndpoint T 1).app (op ⦋0⦌) z.1).2
  have : Mono ((ihom (Δ[1] : SSet.{u})).map (truncatedObjects 0 C).ι) := Functor.map_mono _ _
  refine ⟨Subcomplex.lift k hk, ?_, ?_⟩
  · rw [← cancel_mono (eilenbergMacLaneObjects C 0).ι, Category.assoc, Subcomplex.lift_ι,
      eilenbergMacLaneZeroToPointed_ι, Category.id_comp]
  · rw [← cancel_mono (pointedObjects T).ι,
      ← cancel_mono ((ihom (Δ[1] : SSet.{u})).map (truncatedObjects 0 C).ι)]
    simp only [Category.assoc, T, eilenbergMacLaneZeroToPointed_ι, Subcomplex.lift_ι,
      Category.id_comp]
    rfl

variable (C) in
/-- The equivalence `τ≤0 C ⟶ N(Disc C)` of HTT Notation 5.5.6.2, the unit of the nerve
adjunction. -/
@[expose] def truncatedObjectsZeroToNerve :
    (truncatedObjects 0 C : SSet.{u}) ⟶ nerve (discreteObjectsCategory C) :=
  nerveAdjunction.unit.app (truncatedObjects 0 C : SSet.{u})

/-- The functor `τ≤0 C ⟶ N(Disc C)` is a categorical equivalence. -/
theorem isCategoricalEquivalence_truncatedObjectsZeroToNerve [C.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence (truncatedObjectsZeroToNerve C) :=
  isCategoricalEquivalence_truncatedObjects_zero_nerveUnit C

/-- The functor `EM_0(C) ⟶ N(Disc C)` which takes a pointed object `1 ⟶ A` to `A`. -/
def eilenbergMacLaneZeroUnderlying (hC : ConnectivityAmbient C) :
    (eilenbergMacLaneObjects C 0 : SSet.{u}) ⟶ nerve (discreteObjectsCategory C) :=
  eilenbergMacLaneZeroToPointed hC ≫ pointedObjectsTarget _ ≫ truncatedObjectsZeroToNerve C

/-- The object of `EM_0(C)` underlying `eilenbergMacLaneZeroToPointed` is the target of
`1 ⟶ A`. -/
theorem eilenbergMacLaneZeroToPointed_target_ι (hC : ConnectivityAmbient C) :
    eilenbergMacLaneZeroToPointed hC ≫ pointedObjectsTarget _ ≫ (truncatedObjects 0 C).ι =
      (eilenbergMacLaneObjects C 0).ι ≫ arrowEndpoint C 1 := by
  rw [← eilenbergMacLaneZeroToPointed_ι hC, pointedObjectsTarget]
  simp only [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]

/-- `(τ≤0 C)_* ⟶ N(Disc C)_*`, induced by `τ≤0 C ≃ N(Disc C)`. -/
private def truncatedPointedToNerve [C.Quasicategory] :
    (pointedObjects (truncatedObjects 0 C : SSet.{u}) : SSet.{u}) ⟶
      (pointedObjects (nerve (discreteObjectsCategory C)) : SSet.{u}) :=
  letI : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  pointedObjectsMap (truncatedObjectsZeroToNerve C) fun x ↦
    (isFinal_iff_of_isCategoricalEquivalence isCategoricalEquivalence_truncatedObjectsZeroToNerve
      x).2

private theorem isCategoricalEquivalence_truncatedPointedToNerve [C.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence (truncatedPointedToNerve (C := C)) := by
  have : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hf := isCategoricalEquivalence_truncatedObjectsZeroToNerve (C := C)
  have key {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
      (hf : SimplicialMap.IsCategoricalEquivalence f) {P : ObjectProperty A.HomotopyCategory}
      {Q : ObjectProperty B.HomotopyCategory}
      (hQ : ∀ {x y : B.HomotopyCategory}, Nonempty (x ≅ y) → (Q x ↔ Q y))
      (hPQ : ∀ a : A _⦋0⦌, P (HomotopyCategory.mk a) ↔
        Q (HomotopyCategory.mk (f.app (op ⦋0⦌) a)))
      {S : A.Subcomplex} {T : B.Subcomplex} (hS : S = fullSubcategory A P)
      (hT : T = fullSubcategory B Q) (g : (S : SSet.{u}) ⟶ (T : SSet.{u}))
      (hg : g ≫ T.ι = S.ι ≫ f) : SimplicialMap.IsCategoricalEquivalence g := by
    subst hS hT
    exact isCategoricalEquivalence_fullSubcategoryMap hQ hf hPQ g hg
  have hiso {x y : (nerve (discreteObjectsCategory C)).HomotopyCategory} (e : Nonempty (x ≅ y))
      (hx : stronglyFinal _ x) : stronglyFinal _ y :=
    (stronglyFinal_iff_isFinal _).2
      (isFinal_of_nonempty_iso ((stronglyFinal_iff_isFinal _).1 hx) e)
  refine key (hf.functorSimplicialSet_postcomp (Δ[1] : SSet.{u})) ?_ (fun a ↦ ?_)
    (pointedObjects_eq_fullSubcategory _) (pointedObjects_eq_fullSubcategory _) _
      (pointedObjectsMap_ι _ _)
  · rintro x y ⟨e⟩
    let F := mapHomotopyCategory (arrowEndpoint (nerve (discreteObjectsCategory C)) 0)
    exact ⟨hiso ⟨F.mapIso e⟩, hiso ⟨F.mapIso e.symm⟩⟩
  · have h : (arrowEndpoint _ 0).app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u})).map
        (truncatedObjectsZeroToNerve C)).app (op ⦋0⦌) a) =
        (truncatedObjectsZeroToNerve C).app (op ⦋0⦌) ((arrowEndpoint _ 0).app (op ⦋0⦌) a) :=
      ConcreteCategory.congr_hom (congr_app
        (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp 0
          (truncatedObjectsZeroToNerve C)) (op ⦋0⦌)) a
    refine (stronglyFinal_iff_isFinal (HomotopyCategory.mk _)).trans
      (Iff.trans ?_ (stronglyFinal_iff_isFinal (HomotopyCategory.mk _)).symm)
    exact (isFinal_iff_of_isCategoricalEquivalence hf _).symm.trans
      (iff_of_eq (congrArg (IsFinal _) h.symm))

/-- **HTT Proposition 7.2.2.12, degree `0`.** The functor `EM_0(C) ⟶ N(Disc(C)_*)` to the nerve of
the ordinary category of pointed objects of `Disc C`. -/
def eilenbergMacLaneZeroToNerve (hC : ConnectivityAmbient C) :
    (eilenbergMacLaneObjects C 0 : SSet.{u}) ⟶
      nerve (PointedObjectCategory (discreteObjectsCategory C)) :=
  letI := hC.quasicategory
  eilenbergMacLaneZeroToPointed hC ≫ truncatedPointedToNerve ≫ (nervePointedObjectsIso _).inv

/-- **HTT Proposition 7.2.2.12, degree `0`.** `EM_0(C)` is equivalent to the nerve of the ordinary
category of pointed objects of `Disc C`. -/
theorem ConnectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneZeroToNerve
    (hC : ConnectivityAmbient C) :
    SimplicialMap.IsCategoricalEquivalence (eilenbergMacLaneZeroToNerve hC) := by
  have := hC.quasicategory
  have := isIso_eilenbergMacLaneZeroToPointed hC
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    (isCategoricalEquivalence_truncatedPointedToNerve.comp
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _))

/-- `eilenbergMacLaneZeroToNerve` commutes strictly with the functors to `N(Disc C)`. -/
theorem eilenbergMacLaneZeroToNerve_forget (hC : ConnectivityAmbient C) :
    eilenbergMacLaneZeroToNerve hC ≫ nerveMap (PointedObjectCategory.forget _) =
      eilenbergMacLaneZeroUnderlying hC := by
  have := hC.quasicategory
  rw [← nervePointedObjectsIso_hom_target, eilenbergMacLaneZeroToNerve, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, eilenbergMacLaneZeroUnderlying, truncatedPointedToNerve,
    pointedObjectsTarget, pointedObjectsMap_ι_assoc,
    LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, pointedObjectsTarget,
    Category.assoc]

end DegreeZero

/-! ### Group objects of `EM_0(C)` -/

/-- The functor `Grp(C_*) ⟶ Grp(C)` commutes with underlying objects. -/
theorem groupObjectsForget_underlying (C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    groupObjectsForget C hC ≫ groupObjectsUnderlying C =
      groupObjectsUnderlying _ ≫ pointedObjectsTarget C := by
  rw [groupObjectsUnderlying, groupObjectsForget_ι_assoc, evalAtDegree, ihom_map_comp_evalAtVertex]
  rfl

section Classification

variable {C : SSet.{u}}

/-- The functor `Ωⁿ : EM_n(C) ⟶ N(Disc C)`: it takes `1 ⟶ X` to the discrete object
underlying the `n`-fold loop object `ΩⁿX`. -/
def eilenbergMacLaneLoopUnderlying (hC : ConnectivityAmbient C) (n : ℕ) :
    (eilenbergMacLaneObjects C n : SSet.{u}) ⟶ nerve (discreteObjectsCategory C) :=
  eilenbergMacLaneIteratedLoop hC n ≫ eilenbergMacLaneZeroUnderlying hC

/-- The functor `Ωⁿ : EM_n(C) ⟶ τ≤0 C`, whose composite with `τ≤0 C ≃ N(Disc C)` is
`eilenbergMacLaneLoopUnderlying`. -/
def eilenbergMacLaneLoopDiscrete (hC : ConnectivityAmbient C) (n : ℕ) :
    (eilenbergMacLaneObjects C n : SSet.{u}) ⟶ (truncatedObjects 0 C : SSet.{u}) :=
  eilenbergMacLaneIteratedLoop hC n ≫ eilenbergMacLaneZeroToPointed hC ≫ pointedObjectsTarget _

theorem eilenbergMacLaneLoopDiscrete_comp (hC : ConnectivityAmbient C) (n : ℕ) :
    eilenbergMacLaneLoopDiscrete hC n ≫ truncatedObjectsZeroToNerve C =
      eilenbergMacLaneLoopUnderlying hC n := by
  simp only [eilenbergMacLaneLoopDiscrete, eilenbergMacLaneLoopUnderlying,
    eilenbergMacLaneZeroUnderlying, Category.assoc]

/-- As a functor to `C`, `eilenbergMacLaneLoopDiscrete` is the `n`-fold loop functor
`iteratedLoopObject`. -/
theorem eilenbergMacLaneLoopDiscrete_ι (hC : ConnectivityAmbient C) (n : ℕ) :
    letI := hC.quasicategory
    eilenbergMacLaneLoopDiscrete hC n ≫ (truncatedObjects 0 C).ι =
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects n) ≫
        iteratedLoopObject C hC.hasZeroTruncationLimits n ≫ pointedObjectsTarget C := by
  rw [← reassoc_of% eilenbergMacLaneIteratedLoop_ι hC n]
  simp only [eilenbergMacLaneLoopDiscrete, Category.assoc, eilenbergMacLaneZeroToPointed_target_ι]
  rfl

/-- `Ωⁿ⁺¹` is `Ωⁿ` of the loop object. -/
theorem eilenbergMacLaneLoopUnderlying_succ (hC : ConnectivityAmbient C) (n : ℕ) :
    eilenbergMacLaneLoopUnderlying hC (n + 1) =
      eilenbergMacLaneLoop hC n ≫ eilenbergMacLaneLoopUnderlying hC n :=
  Category.assoc _ _ _

/-- `Grp(EM_0(C)) ⟶ Grp(N(Disc C))`, induced by the functor which forgets the base point. -/
private def groupObjectsZeroForget (hC : ConnectivityAmbient C) :
    (groupObjects (eilenbergMacLaneObjects C 0 : SSet.{u}) : SSet.{u}) ⟶
      (groupObjects (nerve (discreteObjectsCategory C)) : SSet.{u}) :=
  letI := hC.quasicategory
  letI : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  letI : (eilenbergMacLaneObjects C 0 : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  letI := isIso_eilenbergMacLaneZeroToPointed hC
  groupObjectsMap (eilenbergMacLaneZeroToPointed hC) (fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _) U).2) ≫
    groupObjectsForget (truncatedObjects 0 C : SSet.{u})
      (admitsFiniteColimits_op_truncatedObjects hC.admitsFiniteColimits_op 0) ≫
    groupObjectsMap (truncatedObjectsZeroToNerve C) (fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        isCategoricalEquivalence_truncatedObjectsZeroToNerve U).2)

private theorem isCategoricalEquivalence_groupObjectsZeroForget (hC : ConnectivityAmbient C) :
    SimplicialMap.IsCategoricalEquivalence (groupObjectsZeroForget hC) := by
  have := hC.quasicategory
  have : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (eilenbergMacLaneObjects C 0 : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have := isIso_eilenbergMacLaneZeroToPointed hC
  exact (isCategoricalEquivalence_groupObjectsMap
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _) _).comp
    ((isCategoricalEquivalence_groupObjectsForget _ _).comp
      (isCategoricalEquivalence_groupObjectsMap
        isCategoricalEquivalence_truncatedObjectsZeroToNerve _))

private theorem groupObjectsZeroForget_underlying (hC : ConnectivityAmbient C) :
    groupObjectsZeroForget hC ≫ groupObjectsUnderlying _ =
      groupObjectsUnderlying _ ≫ eilenbergMacLaneZeroUnderlying hC := by
  have := hC.quasicategory
  have : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have h := groupObjectsForget_underlying (truncatedObjects 0 C : SSet.{u})
    (admitsFiniteColimits_op_truncatedObjects hC.admitsFiniteColimits_op 0)
  rw [groupObjectsZeroForget, Category.assoc, Category.assoc]
  rw [groupObjectsMap_underlying, reassoc_of% h, reassoc_of% groupObjectsMap_underlying,
    eilenbergMacLaneZeroUnderlying]

/-! ### The classification -/

variable [CartesianMonoidalCategory (discreteObjectsCategory C)]

/-- **HTT Proposition 7.2.2.12, degree `1`.** The functor `EM_1(C) ⟶ N(Grp(Disc C))` which
takes `1 ⟶ X` to the discrete object `ΩX` with its group structure. -/
def eilenbergMacLaneOneToGrp (hC : ConnectivityAmbient C) :
    (eilenbergMacLaneObjects C 1 : SSet.{u}) ⟶ nerve (Grp (discreteObjectsCategory C)) :=
  eilenbergMacLaneToGroupObjects hC 0 ≫ groupObjectsZeroForget hC ≫ groupObjectsToNerveGrp _

/-- **HTT Proposition 7.2.2.12, degree `1`.** If groupoid objects of `C` are effective, then
`EM_1(C) ≃ N(Grp(Disc C))`. -/
theorem ConnectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneOneToGrp
    (hC : ConnectivityAmbient C)
    (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) :
    SimplicialMap.IsCategoricalEquivalence (eilenbergMacLaneOneToGrp hC) :=
  (hC.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects hEffective 0).comp
    ((isCategoricalEquivalence_groupObjectsZeroForget hC).comp
      (isCategoricalEquivalence_groupObjectsToNerveGrp _))

/-- The object underlying `eilenbergMacLaneOneToGrp` is the loop object. -/
theorem areHomotopic_eilenbergMacLaneOneToGrp_forget (hC : ConnectivityAmbient C) :
    AreHomotopic (eilenbergMacLaneOneToGrp hC ≫ nerveGrpForget _)
      (eilenbergMacLaneLoopUnderlying hC 1) := by
  have h := (areHomotopic_groupObjectsToNerveGrp_forget (discreteObjectsCategory C)).comp_left
    (eilenbergMacLaneToGroupObjects hC 0 ≫ groupObjectsZeroForget hC)
  rw [Category.assoc _ _ (groupObjectsUnderlying _), groupObjectsZeroForget_underlying] at h
  have h₀ : eilenbergMacLaneLoopUnderlying hC 1 = eilenbergMacLaneLoop hC 0 ≫
      eilenbergMacLaneZeroUnderlying hC :=
    (eilenbergMacLaneLoopUnderlying_succ hC 0).trans (congrArg _ (Category.id_comp _))
  rw [h₀, eilenbergMacLaneOneToGrp, eilenbergMacLaneLoop]
  simpa only [Category.assoc] using h

variable [BraidedCategory (discreteObjectsCategory C)]

/-- The functor `EM_2(C) ⟶ N(CommGrp(Disc C))`. -/
private def eilenbergMacLaneTwoToCommGrp (hC : ConnectivityAmbient C)
    (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) :
    (eilenbergMacLaneObjects C 2 : SSet.{u}) ⟶ nerve (CommGrp (discreteObjectsCategory C)) :=
  letI := hC.quasicategory
  letI : (eilenbergMacLaneObjects C 1 : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  eilenbergMacLaneToGroupObjects hC 1 ≫
    groupObjectsMap (eilenbergMacLaneOneToGrp hC) (fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        (hC.isCategoricalEquivalence_eilenbergMacLaneOneToGrp hEffective) U).2) ≫
    groupObjectsGrpToNerveCommGrp _

/-- **HTT Proposition 7.2.2.12, degrees `n + 2`.** The functor
`EM_{n+2}(C) ⟶ N(CommGrp(Disc C))`, which takes `1 ⟶ X` to the discrete object `Ωⁿ⁺²X` with its
group structure. In degree `2` it is obtained from `EM_2(C) ≃ Grp(EM_1(C)) ≃ Grp(N(Grp(Disc C)))`,
and in degree `n + 3` it is the functor of degree `n + 2` of the loop object. -/
def eilenbergMacLaneToCommGrp (hC : ConnectivityAmbient C)
    (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) (n : ℕ) :
    (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) ⟶
      nerve (CommGrp (discreteObjectsCategory C)) :=
  Nat.rec (motive := fun n ↦ (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) ⟶ _)
    (eilenbergMacLaneTwoToCommGrp hC hEffective) (fun m F ↦ eilenbergMacLaneLoop hC (m + 2) ≫ F) n

variable (hC : ConnectivityAmbient C)
  (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U)

/-- The functor `eilenbergMacLaneToCommGrp` commutes with loop objects. -/
theorem eilenbergMacLaneToCommGrp_succ (n : ℕ) :
    eilenbergMacLaneToCommGrp hC hEffective (n + 1) =
      eilenbergMacLaneLoop hC (n + 2) ≫ eilenbergMacLaneToCommGrp hC hEffective n := by
  unfold eilenbergMacLaneToCommGrp
  rfl

/-- **HTT Proposition 7.2.2.12, degrees `n + 2`.** If groupoid objects of `C` are effective, then
`EM_{n+2}(C) ≃ N(CommGrp(Disc C))`. -/
theorem ConnectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneToCommGrp (n : ℕ) :
    SimplicialMap.IsCategoricalEquivalence (eilenbergMacLaneToCommGrp hC hEffective n) := by
  have := hC.quasicategory
  have hq (n : ℕ) : (eilenbergMacLaneObjects C n : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  induction n with
  | zero =>
    exact (hC.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects hEffective 1).comp
      ((isCategoricalEquivalence_groupObjectsMap
        (hC.isCategoricalEquivalence_eilenbergMacLaneOneToGrp hEffective) _).comp
          (isCategoricalEquivalence_groupObjectsGrpToNerveCommGrp _))
  | succ n ih =>
    rw [eilenbergMacLaneToCommGrp_succ, eilenbergMacLaneLoop, Category.assoc,
      ← groupObjectsMap_underlying _ fun U ↦
        (isGroupObject_comp_iff_of_isCategoricalEquivalence ih U).2]
    exact (hC.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects hEffective (n + 2)).comp
      ((isCategoricalEquivalence_groupObjectsMap ih _).comp
        (isCategoricalEquivalence_groupObjectsUnderlying_nerve_commGrp _))

/-- The group underlying `eilenbergMacLaneToCommGrp` in degree `2` is the loop object of
`1 ⟶ X`, with the group structure of `eilenbergMacLaneOneToGrp`. -/
theorem areHomotopic_eilenbergMacLaneToCommGrp_zero_forget₂Grp :
    AreHomotopic (eilenbergMacLaneToCommGrp hC hEffective 0 ≫ nerveMap (CommGrp.forget₂Grp _))
      (eilenbergMacLaneLoop hC 1 ≫ eilenbergMacLaneOneToGrp hC) := by
  have := hC.quasicategory
  have : (eilenbergMacLaneObjects C 1 : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have h := (areHomotopic_groupObjectsGrpToNerveCommGrp_forget₂Grp
    (discreteObjectsCategory C)).comp_left
      (eilenbergMacLaneToGroupObjects hC 1 ≫ groupObjectsMap (eilenbergMacLaneOneToGrp hC) fun U ↦
        (isGroupObject_comp_iff_of_isCategoricalEquivalence
          (hC.isCategoricalEquivalence_eilenbergMacLaneOneToGrp hEffective) U).2)
  rw [Category.assoc _ _ (groupObjectsUnderlying _), groupObjectsMap_underlying] at h
  have h₀ : eilenbergMacLaneToCommGrp hC hEffective 0 =
      eilenbergMacLaneTwoToCommGrp hC hEffective := by
    unfold eilenbergMacLaneToCommGrp
    rfl
  rw [h₀, eilenbergMacLaneTwoToCommGrp, eilenbergMacLaneLoop]
  simpa only [Category.assoc] using h

/-- The object underlying `eilenbergMacLaneToCommGrp` in degree `n + 2` is `Ωⁿ⁺²`. -/
theorem areHomotopic_eilenbergMacLaneToCommGrp_forget (n : ℕ) :
    AreHomotopic (eilenbergMacLaneToCommGrp hC hEffective n ≫
        nerveMap (CommGrp.forget₂Grp _) ≫ nerveGrpForget _)
      (eilenbergMacLaneLoopUnderlying hC (n + 2)) := by
  induction n with
  | zero =>
    have h := (areHomotopic_eilenbergMacLaneToCommGrp_zero_forget₂Grp hC hEffective).comp_right
      (nerveGrpForget _)
    rw [Category.assoc, Category.assoc] at h
    rw [eilenbergMacLaneLoopUnderlying_succ]
    exact h.trans ((areHomotopic_eilenbergMacLaneOneToGrp_forget hC).comp_left _)
  | succ n ih =>
    rw [eilenbergMacLaneToCommGrp_succ, eilenbergMacLaneLoopUnderlying_succ, Category.assoc]
    exact ih.comp_left _

end Classification

/-! ### The case of an ∞-topos -/

private theorem exists_isLimit_fan {T : SSet.{u}} [T.Quasicategory]
    (hT : AdmitsFiniteColimits T.op) {A : Type u} [Finite A] (z : A → T _⦋0⦌) :
    ∃ (p : T.HomotopyCategory) (π : ∀ a, p ⟶ HomotopyCategory.mk (z a)),
      Nonempty (IsLimit (Fan.mk p π)) := by
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨v, hv⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hT _ (discreteDiagram z)
  obtain ⟨⟨q, hq⟩, rfl⟩ := (simplicialOvercategoryVertexEquiv _).symm.surjective v
  have hlim : IsProductDiagram q := by
    rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply] at hv
  have hz (a : A) : (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a) = z a := by
    rw [hq, discreteDiagram_app_zero]
  obtain rfl : (fun a ↦ (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)) = z :=
    funext hz
  exact ⟨_, _, hlim.nonempty_isLimit_fan⟩

/-- The category of discrete objects has finite products. -/
theorem ConnectivityAmbient.hasFiniteProducts_discreteObjectsCategory {C : SSet.{u}}
    (hC : ConnectivityAmbient C) : HasFiniteProducts (discreteObjectsCategory C) := by
  have := hC.quasicategory
  have : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have (A : Type u) [Finite A] : HasLimitsOfShape (Discrete A) (discreteObjectsCategory C) := by
    refine ⟨fun F ↦ ?_⟩
    obtain ⟨p, π, ⟨h⟩⟩ := exists_isLimit_fan
      (admitsFiniteColimits_op_truncatedObjects hC.admitsFiniteColimits_op 0)
      fun a ↦ HomotopyCategory.objEquiv (F.obj ⟨a⟩)
    have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) := ⟨⟨⟨_, h⟩⟩⟩
    exact hasLimit_of_iso Discrete.natIsoFunctor.symm
  exact ⟨fun n ↦ hasLimitsOfShape_of_equivalence
    (Discrete.equivalence (Equiv.ulift.{u} (α := Fin n)))⟩

section InfinityTopos

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)

include hX

/-- **HTT Lemmas 7.2.2.10 and 7.2.2.11** for an ∞-topos: the loop functor is an equivalence
`EM_{m+1}(X) ≃ Grp(EM_m(X))`. Groupoid objects of `X` are effective by HTT Theorem 6.1.0.6. -/
theorem IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects (m : ℕ) :
    SimplicialMap.IsCategoricalEquivalence
      (eilenbergMacLaneToGroupObjects hX.connectivityAmbient m) :=
  hX.connectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects
    (SiteSheafUniversalProperty.giraud hX).2.2.2 m

/-- **HTT Proposition 7.2.2.12, degree `0`.** For an ∞-topos `X`, `EM_0(X)` is equivalent to the
nerve of the ordinary category of pointed objects of `Disc X`. -/
theorem IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneZeroToNerve :
    SimplicialMap.IsCategoricalEquivalence (eilenbergMacLaneZeroToNerve hX.connectivityAmbient) :=
  hX.connectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneZeroToNerve

variable [CartesianMonoidalCategory (discreteObjectsCategory X)]

/-- **HTT Proposition 7.2.2.12, degree `1`.** For an ∞-topos `X`, `EM_1(X)` is equivalent to the
nerve of the ordinary category of group objects of `Disc X`. -/
theorem IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneOneToGrp :
    SimplicialMap.IsCategoricalEquivalence (eilenbergMacLaneOneToGrp hX.connectivityAmbient) :=
  hX.connectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneOneToGrp
    (SiteSheafUniversalProperty.giraud hX).2.2.2

/-- **HTT Proposition 7.2.2.12, degrees `n + 2`.** For an ∞-topos `X`, `EM_{n+2}(X)` is equivalent
to the nerve of the ordinary category of commutative group objects of `Disc X`. -/
theorem IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneToCommGrp
    [BraidedCategory (discreteObjectsCategory X)] (n : ℕ) :
    SimplicialMap.IsCategoricalEquivalence
      (eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 n) :=
  hX.connectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneToCommGrp
    (SiteSheafUniversalProperty.giraud hX).2.2.2 n

end InfinityTopos

end

end HigherToposTheory
