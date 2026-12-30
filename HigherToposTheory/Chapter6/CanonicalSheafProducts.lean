module

public import HigherToposTheory.Chapter6.CanonicalTopologies
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
public import HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SmallUniversalColimits
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.MonomorphismFactorization
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Canonical sheaves carry coproducts to products

[HTT, Lemma 6.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=615). Let `C` be a
small ∞-category with finite limits, `X` a semitopos in which coproducts are disjoint, and
`f : C ⟶ X` a fully faithful left exact functor. If a small family of morphisms `u a : x a ⟶ c` of
`C` is such that the `f (u a)` exhibit `f c` as a coproduct of the `f (x a)`, then every sheaf `F`
for the canonical topology exhibits `F c` as a product of the `F (x a)`.

## Main declarations

- `SiteSheaves.smallCanonicalTopology`: the canonical topology on `C`, for `C : SSet.{u}` and
  `X : SSet.{u + 1}`. A sieve covers exactly when its lift is a canonical covering in the sense of
  HTT Definition 6.2.4.1 (`mem_smallCanonicalTopology_iff`).
- `SiteSheaves.isLimitDiagram_of_isCoproductDiagram_comp`: the lemma, for a cone `q` in `C`.
- `SiteSheaves.isProductDiagram_familyValueCone`: the lemma, for a family of morphisms.
- `SiteSheaves.isWeaklyContractible_kanValue_of_isInitial`: the empty family. If `f c` is initial,
  then `F c` is contractible. This needs neither full faithfulness nor disjointness.
- `IsInfinityTopos.isLimitDiagram_of_isCoproductDiagram_comp`: the case of an ∞-topos `X`.

## Hypotheses

The Book has no definition of a semitopos. The properties of `X` used here are: small colimits exist
(`hColim`) and are universal (`hUniv`), and coproducts are disjoint (`hDis`). A semitopos has the
first two. Effectiveness of groupoids and presentability are not used. Of `C` only pullbacks are
used, and of `f` only that it is fully faithful and preserves pullbacks. Disjointness is a
hypothesis of the printed lemma, and it stays a hypothesis in the case of an ∞-topos, where it holds
by HTT Theorem 6.1.0.6.

## Route

`SiteSheaves.isLimitDiagram_of_disjoint_covering` is applied to the family `u`.

- A sieve containing all `u a` is a canonical covering, by the criterion with subobjects of
  `isCanonicalCovering_iff_forall_isIso`.
- An object `d` over `x a` and `x b` with `a ≠ b` has initial image by disjointness
  (`DisjointCoproductPullback.initial_of_off_diagonal_cone`), so the empty sieve covers `d`.
- `f (u a)` is the inclusion of a summand, which is a monomorphism by disjointness. Since `f` is
  fully faithful and preserves pullbacks, `u a` is a monomorphism (`isMonomorphism_of_map`).

Private declarations of the files under `import all` are used for squares and cones over discrete
diagrams.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SiteSheaves

/-! ### The homotopy category of the lift of a simplicial set -/

/-- An edge of the lift of `C` to the next universe, as an edge of `C`. -/
@[expose] def loweredEdge {C : SSet.{u}} {x y : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌}
    (e : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge x y) : C.Edge x.down y.down :=
  Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)

theorem homMk_loweredEdge_comp {C : SSet.{u}}
    {x y z : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌}
    {a : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge x y}
    {b : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge y z}
    {c : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge x z} (t : Edge.CompStruct a b c) :
    homMk (loweredEdge a) ≫ homMk (loweredEdge b) = homMk (loweredEdge c) :=
  HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk t.simplex.down
    (congrArg ULift.down t.d₂) (congrArg ULift.down t.d₀) (congrArg ULift.down t.d₁))

/-- The functor from the homotopy category of the lift of `C` to the homotopy category of `C`. -/
@[expose] def loweringFunctor (C : SSet.{u}) :
    ((SSet.uliftFunctor.{u + 1, u}).obj C).HomotopyCategory ⥤ C.HomotopyCategory :=
  Truncated.HomotopyCategory.lift
    (V := (truncation 2).obj ((SSet.uliftFunctor.{u + 1, u}).obj C))
    (fun x ↦ HomotopyCategory.mk (ULift.down x)) (fun e ↦ homMk (loweredEdge (Edge.ofTruncated e)))
    (fun x ↦ HomotopyCategory.homMk_id (ULift.down x))
    (fun h ↦ homMk_loweredEdge_comp (Edge.CompStruct.ofTruncated h))

theorem loweringFunctor_map_homMk {C : SSet.{u}} {x y : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌}
    (e : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge x y) :
    (loweringFunctor C).map (homMk e) = homMk (loweredEdge e) :=
  Category.id_comp _

/-- The sieve on the lift of `c` given by a sieve on `c`. -/
@[expose] def liftedSieve {C : SSet.{u}} {c : C _⦋0⦌} (S : Sieve (HomotopyCategory.mk c)) :
    Sieve (HomotopyCategory.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (ULift.up c)) :=
  Sieve.functorPullback (loweringFunctor C)
    (X := HomotopyCategory.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (ULift.up c)) S

theorem liftedSieve_homMk_iff {C : SSet.{u}} {c : C _⦋0⦌} (S : Sieve (HomotopyCategory.mk c))
    {y : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌}
    (e : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge y (ULift.up c)) :
    (liftedSieve S).arrows (homMk e) ↔ S.arrows (homMk (loweredEdge e)) :=
  iff_of_eq (congrArg _ (loweringFunctor_map_homMk e))

/-- A Grothendieck topology on the homotopy category of the lift of `C`, as a Grothendieck topology
on the homotopy category of `C`. -/
private def loweredTopology {C : SSet.{u}} [C.Quasicategory]
    (K : GrothendieckTopology ((SSet.uliftFunctor.{u + 1, u}).obj C).HomotopyCategory) :
    GrothendieckTopology C.HomotopyCategory where
  sieves x := {S | liftedSieve (c := HomotopyCategory.objEquiv x) S ∈ K _}
  top_mem' x := K.top_mem _
  pullback_stable' x y S g hS := by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    have h := K.pullback_stable (homMk (uliftEdge e)) hS
    refine (congrArg (· ∈ K _) ?_).mpr h
    ext Z k
    change S.arrows ((loweringFunctor C).map k ≫ homMk e) ↔
      S.arrows ((loweringFunctor C).map (k ≫ homMk (uliftEdge e)))
    rw [Functor.map_comp, loweringFunctor_map_homMk]
    rfl
  transitive' x S hS R hR := by
    refine K.transitive hS _ fun Y k hk ↦ ?_
    refine (congrArg (· ∈ K _) ?_).mpr (hR hk)
    ext Z l
    change R.arrows ((loweringFunctor C).map (l ≫ k)) ↔
      R.arrows ((loweringFunctor C).map l ≫ (loweringFunctor C).map k)
    rw [Functor.map_comp]

/-- **Pullbacks in the lift of an ∞-category.** If `C` has pullbacks, so does its lift to the next
universe. -/
theorem isCartesianFibration_arrowEndpoint_lift {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) :
    IsCartesianFibration (arrowEndpoint ((SSet.uliftFunctor.{u + 1, u}).obj C) 1) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory := (quasicategory_ulift_iff C).2 ‹_›
  refine isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦ ?_
  let e := uliftHornIso.{u, u + 1} 2 2
  let p' := fullyFaithfulSSetULift.{u, u + 1}.preimage (e.hom ≫ p)
  obtain ⟨v, hv⟩ := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hC p'
  have hq := isLimitDiagram_printedYonedaLiftedCone _
    ((isInfinityLimit_iff_isLimitDiagram _ v).1 hv)
  let q := (simplicialOvercategoryVertexEquiv _ v).val
  have hp : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ e.inv) ≫
        (printedYonedaLiftedConeIso _).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map q = p := by
    have h : simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫
        (printedYonedaLiftedConeIso (Λ[2, 2] : SSet.{u})).inv ≫
          (SSet.uliftFunctor.{u + 1, u}).map q = e.hom ≫ p := by
      rw [← Category.assoc]
      refine (congrArg (· ≫ (SSet.uliftFunctor.{u + 1, u}).map q)
        (printedYonedaLiftedConeIso_diagram.{u} (Λ[2, 2] : SSet.{u}))).trans ?_
      refine ((SSet.uliftFunctor.{u + 1, u}).map_comp _ _).symm.trans ?_
      exact (congrArg _ (simplicialOvercategoryVertexEquiv _ v).property).trans
        (fullyFaithfulSSetULift.{u, u + 1}.map_preimage _)
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    exact (congrArg (e.inv ≫ ·) h).trans (Iso.inv_hom_id_assoc e p)
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨_, hp⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact (isLimitDiagram_iff_of_iso e.symm _).1 hq

/-! ### The canonical topology on a small ∞-category -/

private theorem quasicategory_lift (C : SSet.{u}) [C.Quasicategory] :
    ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
  (quasicategory_ulift_iff C).2 inferInstance

private theorem small_lift (C : SSet.{u}) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj C) := fun d ↦
  inferInstanceAs (Small.{u} (ULift.{u + 1} (C.obj d)))

variable {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
  (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ X)
  (hC : IsCartesianFibration (arrowEndpoint C 1))
  (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
    IsPullbackSquare σ → IsPullbackSquare (σ ≫ f))
  (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
  (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
    ∃ v, IsInfinityColimit d v)

/-- **The canonical topology on a small ∞-category.** A sieve on `c` covers when its lift to the
universe of `X` is a canonical covering of `c` relative to `f`. -/
def smallCanonicalTopology : InfinityGrothendieckTopology C :=
  have := quasicategory_lift C
  have := small_lift C
  have := small_simplexCategoryNerve_op.{u}
  (infinityGrothendieckTopologyEquivHomotopy C).symm
    (loweredTopology (canonicalHomotopyGrothendieckTopology.{u} f
      (isCartesianFibration_arrowEndpoint_lift hC) hf (hUniv _)
      (fun d ↦ hColim _ d) (fun A _ ↦ have := small_nerve_discrete A; hUniv _)
      (fun A _ d ↦ have := small_nerve_discrete A; hColim _ d)))

theorem mem_smallCanonicalTopology_iff {c : C _⦋0⦌} (S : ObjectSieve c) :
    S ∈ (smallCanonicalTopology f hC hf hUniv hColim).sieves c ↔
      IsCanonicalCovering.{u} f (liftedSieve ((sieveEquivObjectSieve c).symm S)) := by
  have := quasicategory_lift C
  have := small_lift C
  have := small_simplexCategoryNerve_op.{u}
  exact mem_canonicalHomotopyGrothendieckTopology_iff.{u} f
    (isCartesianFibration_arrowEndpoint_lift hC) hf (hUniv _)
    (fun d ↦ hColim _ d) (fun A _ ↦ have := small_nerve_discrete A; hUniv _)
    (fun A _ d ↦ have := small_nerve_discrete A; hColim _ d) _

omit [C.Quasicategory] in
include hUniv hColim in
theorem isCanonicalCovering_liftedSieve_iff {c : C _⦋0⦌} (S : Sieve (HomotopyCategory.mk c)) :
    IsCanonicalCovering.{u} f (liftedSieve S) ↔
      ∀ m : InfinityMonoOver (f.app (op ⦋0⦌) (ULift.up c)),
        (∀ (y : C _⦋0⦌) (g : C.Edge y c), S.arrows (homMk g) →
          ∃ h : HomotopyCategory.mk (f.app (op ⦋0⦌) (ULift.up y)) ⟶ HomotopyCategory.mk m.source,
            h ≫ homMk m.hom = homMk ((uliftEdge g).map f)) → IsIso (homMk m.hom) := by
  have := small_lift C
  have := small_simplexCategoryNerve_op.{u}
  refine (isCanonicalCovering_iff_forall_isIso.{u} f (hUniv _)
    (fun d ↦ hColim _ d) (fun A _ ↦ have := small_nerve_discrete A; hUniv _)
    (fun A _ d ↦ have := small_nerve_discrete A; hColim _ d) _).trans
    (forall_congr' fun m ↦ imp_congr_left ⟨fun h y g hg ↦ h _ (uliftEdge g)
      ((liftedSieve_homMk_iff S _).2 hg), fun h y g hg ↦ h y.down (loweredEdge g)
        ((liftedSieve_homMk_iff S _).1 hg)⟩)

/-! ### HTT Lemma 6.2.4.4 -/

section Initial

private theorem small_of_isInitial {K : SSet.{u + 1}} (hK : Limits.IsInitial K) :
    FunctorToTypes.Small.{u} K := fun d ↦ by
  have : IsEmpty (K.obj d) := ⟨fun a ↦
    ((hK.to (SSet.uliftFunctor.{u + 1, u}.obj ((SimplicialObject.const (Type u)).obj PEmpty))).app
      d a).down.elim⟩
  infer_instance

include hColim in
omit [X.Quasicategory] in
private theorem hasInitialObject : HasInitialObject X := by
  have := small_of_isInitial.{u} initialIsInitial
  obtain ⟨v, hv⟩ := hColim (⊥_ SSet.{u + 1}) (initial.to X)
  exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial (C := X) initialIsInitial _).1
    ((isInfinityColimit_iff_isColimitDiagram _ v).1 hv)⟩

include hColim in
omit [X.Quasicategory] in
private theorem admitsPushouts : AdmitsPushouts X := fun p ↦ by
  have : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun d ↦
    Countable.toSmall _
  obtain ⟨v, hv⟩ := hColim _ p
  exact ⟨_, (simplicialUndercategoryVertexEquiv _ v).property,
    (isInfinityColimit_iff_isColimitDiagram _ v).1 hv⟩

/-- A monomorphism into an initial object is an equivalence. -/
private theorem isIso_of_isMonomorphism_of_isInitial {z x : X _⦋0⦌} {m : X.Edge z x}
    (hm : IsMonomorphism m)
    (hx : LeanFormalizations.Quasicategories.IsInitial X x) : IsIso (homMk m) := by
  obtain ⟨hI⟩ := ((SimplicialMap.isHInitial_iff_isInitial x).2 hx).isInitial_homotopyCategory
  refine ⟨hI.to _, hm.homMk_cancel ?_, hI.hom_ext _ _⟩
  rw [Category.assoc, hI.hom_ext (hI.to _ ≫ homMk m) (𝟙 _), Category.comp_id, Category.id_comp]

private theorem homMk_map_comp {Y Z : SSet.{u}} {a b c : Y _⦋0⦌} {k : Y.Edge a b} {l : Y.Edge b c}
    {m : Y.Edge a c} (h : homMk k ≫ homMk l = homMk m) (F : Y ⟶ Z) :
    homMk (k.map F) ≫ homMk (l.map F) = homMk (m.map F) := by
  have := congrArg (mapHomotopyCategory F).map h
  rw [Functor.map_comp] at this
  exact this

end Initial

/-- The empty sieve covers every object whose image is initial. -/
theorem bot_mem_smallCanonicalTopology {c : C _⦋0⦌}
    (hc : LeanFormalizations.Quasicategories.IsInitial X (f.app (op ⦋0⦌) (ULift.up c))) :
    (⊥ : ObjectSieve c) ∈ (smallCanonicalTopology f hC hf hUniv hColim).sieves c := by
  rw [mem_smallCanonicalTopology_iff, OrderIso.map_bot,
    isCanonicalCovering_liftedSieve_iff f hUniv hColim]
  exact fun m _ ↦ isIso_of_isMonomorphism_of_isInitial m.isMonomorphism hc

/-- **HTT Lemma 6.2.4.4 for the empty family.** If the image of `c` in `X` is initial, then the
value at `c` of every sheaf for the canonical topology is contractible. -/
theorem isWeaklyContractible_kanValue_of_isInitial {c : C _⦋0⦌}
    (hc : LeanFormalizations.Quasicategories.IsInitial X (f.app (op ⦋0⦌) (ULift.up c)))
    {F : (presheaves C) _⦋0⦌}
    (hF : F ∈ (sheavesOnSite (smallCanonicalTopology f hC hf hUniv hColim)).obj (op ⦋0⦌)) :
    IsWeaklyContractible (presheaves.kanValue F c).obj :=
  isWeaklyContractible_kanValue_of_isLocal (fun d hd ↦ by
    obtain ⟨w, hm, hw⟩ := exists_correspondsToSieve_bot d
    exact ⟨w, ⟨hm, d, ⊥, hd, hw⟩, hw⟩) ((mem_sheavesOnSite_iff _ _).1 hF)
      (bot_mem_smallCanonicalTopology f hC hf hUniv hColim hc)

/-- **HTT Lemma 6.2.4.4.** Let `f` be a fully faithful functor which preserves pullbacks, from a
small ∞-category `C` with pullbacks to an ∞-category `X` with universal small colimits and disjoint
coproducts. If `f` carries the cone `q` over a small discrete diagram of `C` to a coproduct diagram,
then every sheaf `F` for the canonical topology carries `q` to a limit diagram. The empty family is
included. -/
theorem isLimitDiagram_of_isCoproductDiagram_comp (hfull : SimplicialMap.IsFullyFaithful f)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) {A : Type (u + 1)} [Small.{u} A]
    (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C) (hq : IsCoproductDiagram (q ≫ f))
    {F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u}}
    (hF : functionSpaceVertexEquiv _ _ F ∈
      (sheavesOnSite (smallCanonicalTopology f hC hf hUniv hColim)).obj (op ⦋0⦌)) :
    IsLimitDiagram (liftedOppositeCone q ≫ F) := by
  have := quasicategory_lift C
  have := small_nerve_discrete A
  have := small_simplexCategoryNerve_op.{u}
  have hbot := small_of_isInitial.{u} initialIsInitial
  let c : C _⦋0⦌ := (SSet.yonedaEquiv (simplicialJoinInr _ (Δ[0] : SSet.{u + 1}) ≫ q)).down
  let k (a : A) := joinConeLeg q (SSet.yonedaEquiv (discreteNerveVertex A a))
  let x (a : A) : C _⦋0⦌ :=
    ((simplicialJoinInl _ Δ[0] ≫ q).app _ (SSet.yonedaEquiv (discreteNerveVertex A a))).down
  let g (a : A) : C.Edge (x a) c := loweredEdge (k a)
  have hleg (a : A) : (joinConeLeg (q ≫ f) (SSet.yonedaEquiv (discreteNerveVertex A a))).edge =
      ((uliftEdge (g a)).map f).edge := by
    rw [joinConeLeg_edge, ← Category.assoc, SSet.yonedaEquiv_comp, ← joinConeLeg_edge]
    rfl
  have hsource (a : A) : f.app (op ⦋0⦌) (ULift.up (x a)) =
      SSet.yonedaEquiv (discreteNerveVertex A a ≫ simplicialJoinInl _ Δ[0] ≫ q ≫ f) := by
    rw [← Category.assoc (simplicialJoinInl _ _), SSet.yonedaEquiv_comp]
    rfl
  refine isLimitDiagram_of_disjoint_covering (isCartesianFibration_arrowEndpoint_lift hC) g q rfl
    (fun a ↦ rfl) (fun S hS ↦ ?_) (fun a b hab d p r hpr ↦ ?_) (fun a ↦ ?_)
      ((mem_sheavesOnSite_iff _ _).1 hF)
  · rw [mem_smallCanonicalTopology_iff, OrderIso.symm_apply_apply,
      isCanonicalCovering_liftedSieve_iff f hUniv hColim]
    intro m hm
    have hc : IsIso (homMk (Edge.id (SSet.yonedaEquiv
        (simplicialJoinInr _ (Δ[0] : SSet.{u + 1}) ≫ q ≫ f)))) := by
      rw [HomotopyCategory.homMk_id]; infer_instance
    refine (isEffectiveEpimorphism_iff_forall_joinConeLeg_comp (hUniv _) (fun d ↦ hColim _ d)
      (hUniv _) (fun d ↦ hColim _ d) hq (Edge.id _)).1
        (isEffectiveEpimorphism_of_isIso _ hc) m fun k ↦ ?_
    obtain ⟨a, rfl⟩ : ∃ a, SSet.yonedaEquiv (discreteNerveVertex A a) = k := by
      let k' : ComposableArrows (Discrete A) 0 := k
      exact ⟨(k'.obj 0).as, (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans
        (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (by subsingleton))⟩
    obtain ⟨h, hh⟩ := hm _ (g a) (hS a)
    refine ⟨h, hh.trans ?_⟩
    rw [HomotopyCategory.homMk_id, Category.comp_id]
    exact congrArg homMk (Edge.ext (hleg a).symm)
  · refine bot_mem_smallCanonicalTopology f hC hf hUniv hColim ?_
    refine DisjointCoproductPullback.initial_of_off_diagonal_cone (hasInitialObject hColim)
      (admitsPushouts hColim) (hUniv _) hDis (q ≫ f) hq hab
        (((uliftEdge p).map f).ofEq rfl (hsource a)) (((uliftEdge r).map f).ofEq rfl (hsource b))
        ?_
    have h₁ := homMk_map_comp (homMk_uliftEdge_comp_iff.2
      (HomotopyCategory.homMk_comp_homMk (p.compStruct (g a)))) f
    have h₂ := homMk_map_comp (homMk_uliftEdge_comp_iff.2
      (hpr.symm.trans (HomotopyCategory.homMk_comp_homMk (p.compStruct (g a))))) f
    exact (homMk_comp_homMk_congr' (f₃ := (uliftEdge (p.comp (g a))).map f) rfl
      ((hleg a).symm.trans (joinConeLeg_vertex_edge _ a)) rfl h₁).trans
        (homMk_comp_homMk_congr' (f₃ := (uliftEdge (p.comp (g a))).map f) rfl
      ((hleg b).symm.trans (joinConeLeg_vertex_edge _ b)) rfl h₂).symm
  · refine isMonomorphism_of_map (isCartesianFibration_arrowEndpoint_lift hC) hfull hf ?_
    refine isMonomorphism_of_isCartesianEdge_minSquare _ ?_
    have h := TruncatedCoproductMorphisms.minSquare_cartesian_of_coproduct
      (fun d ↦ hColim _ d) (hasInitialObject hColim) (admitsPushouts hColim) (hUniv _) (hUniv _)
      hDis (q ≫ f) hq a
    rwa [← SSet.yonedaEquiv.symm_apply_apply (DisjointCoproductPullback.summand (q ≫ f) a),
      ← joinConeLeg_vertex_edge, hleg] at h

/-! ### Families of morphisms -/

section Families

variable {A : Type (u + 1)} {c : C _⦋0⦌} {x : A → C _⦋0⦌} (g : ∀ a, C.Edge (x a) c)

private theorem discreteNerve_ext {B : Type u} {Z : SSet.{u}} {h k : nerve (Discrete B) ⟶ Z}
    (H : ∀ b, discreteNerveVertex B b ≫ h = discreteNerveVertex B b ≫ k) : h = k := by
  rw [← cancel_epi (discreteNerveIsoCoproduct B).inv]
  refine Sigma.hom_ext _ _ fun b ↦ ?_
  rw [← Category.assoc, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι, H]

private theorem discreteCone_ext {B : Type u} {Z : SSet.{u}} {z : Z _⦋0⦌}
    {G G' : simplicialJoin (nerve (Discrete B)) (Δ[0] : SSet.{u}) ⟶ Z}
    (h : simplicialJoinInr _ Δ[0] ≫ G = SSet.const z)
    (h' : simplicialJoinInr _ Δ[0] ≫ G' = SSet.const z)
    (H : ∀ b, DisjointCoproductPullback.summand G b = DisjointCoproductPullback.summand G' b) :
    G = G' := by
  let E := simplicialOvercategoryHomEquiv (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z)
  suffices (E _).symm ⟨G, h⟩ = (E _).symm ⟨G', h'⟩ from
    congrArg Subtype.val ((E _).symm.injective this)
  refine discreteNerve_ext fun b ↦ (E _).injective (Subtype.ext ?_)
  rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (cancel_epi (simplicialJoinStdIso.{u} 0 0).inv).1 (H b)

/-- The cone of a family of edges is compatible with maps of simplicial sets. -/
theorem edgeFamilyCone_comp {Y Z : SSet.{u}} {B : Type u} {t : Y _⦋0⦌} {y : B → Y _⦋0⦌}
    (e : ∀ b, Y.Edge (y b) t) (h : Y ⟶ Z) :
    edgeFamilyCone e ≫ h = edgeFamilyCone fun b ↦ (e b).map h := by
  refine discreteCone_ext (z := h.app _ t) ?_ (simplicialJoinInr_comp_edgeFamilyCone _) fun b ↦ ?_
  · rw [← Category.assoc, simplicialJoinInr_comp_edgeFamilyCone, SSet.const_comp]
  · apply SSet.yonedaEquiv.injective
    rw [DisjointCoproductPullback.summand_comp, SSet.yonedaEquiv_comp, ← joinConeLeg_vertex_edge,
      joinConeLeg_edgeFamilyCone_edge, ← joinConeLeg_vertex_edge, joinConeLeg_edgeFamilyCone_edge]
    rfl

/-- The cone in `spaces` over the values `F (x a)`, with cone point `F c`, given by the values of a
presheaf `F` on the morphisms `g a : x a ⟶ c`. -/
@[expose] def familyValueCone (F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u}) :
    simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ spaces.{u} :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (discreteNerveOpIso A).inv) ≫
    liftedOppositeCone (edgeFamilyCone fun a ↦ uliftEdge (g a)) ≫ F

omit [C.Quasicategory] in
/-- The diagram of `familyValueCone g F` is the family of the values `F (x a)`. -/
theorem simplicialJoinInr_comp_familyValueCone
    (F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u}) :
    simplicialJoinInr _ _ ≫ familyValueCone g F =
      discreteDiagram fun a ↦ F.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (x a))) := by
  have h : simplicialJoinInl _ Δ[0] ≫ edgeFamilyCone (fun a ↦ uliftEdge (g a)) =
      discreteDiagram fun a ↦
        (ULift.up (x a) : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌) := by
    refine discreteNerve_ext fun a ↦ SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, edgeFamilyCone_app_discreteNerveVertex,
      discreteNerveVertex_comp_discreteDiagram, Equiv.apply_symm_apply]
  have h' : simplicialJoinInr _ _ ≫ familyValueCone g F =
      ((discreteNerveOpIso A).inv ≫ SSet.opFunctor.map
        (simplicialJoinInl _ Δ[0] ≫ edgeFamilyCone (fun a ↦ uliftEdge (g a)))) ≫
          (liftedOppositeIso C).inv ≫ F := by
    rw [familyValueCone, liftedOppositeCone, ← Category.assoc, simplicialJoinInr_naturality,
      Category.assoc, Category.assoc, Category.assoc, ← oppositeCoconeDiagram_restrict_assoc]
  rw [h', h, discreteNerveOpIso_inv_comp_op_discreteDiagram]
  refine discreteNerve_ext fun a ↦ SSet.yonedaEquiv.injective ?_
  rw [← Category.assoc, discreteNerveVertex_comp_discreteDiagram,
    discreteNerveVertex_comp_discreteDiagram, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

/-- **HTT Lemma 6.2.4.4, for a family of morphisms.** If the morphisms `f (g a)` exhibit `f c` as a
coproduct of the `f (x a)`, then for every sheaf `F` for the canonical topology the maps `F (g a)`
exhibit `F c` as a product of the `F (x a)`. -/
theorem isProductDiagram_familyValueCone (hfull : SimplicialMap.IsFullyFaithful f)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) [Small.{u} A]
    (hg : IsCoproductDiagram (edgeFamilyCone fun a ↦ (uliftEdge (g a)).map f))
    {F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u}}
    (hF : functionSpaceVertexEquiv _ _ F ∈
      (sheavesOnSite (smallCanonicalTopology f hC hf hUniv hColim)).obj (op ⦋0⦌)) :
    IsProductDiagram (familyValueCone g F) := by
  rw [← edgeFamilyCone_comp] at hg
  exact (isLimitDiagram_iff_of_iso (discreteNerveOpIso A).symm _).1
    (isLimitDiagram_of_isCoproductDiagram_comp f hC hf hUniv hColim hfull hDis _ hg hF)

end Families

end SiteSheaves

/-- **Small colimits in an ∞-topos.** An ∞-topos has all small colimits, and they are universal. -/
theorem IsInfinityTopos.smallColimits_universal {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    HasSmallUniversalColimits.{u + 1, u} X ∧
      ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
        ∃ c, IsInfinityColimit d c := by
  have := hX.connectivityAmbient.quasicategory
  obtain ⟨C, _, L, R, hAdj, hR, hL, -⟩ := hX
  let D := (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj spaces.{u}
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ D := uliftFunctorSelfIso.{u + 1} _
  have : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  have he : IsLeftExact e.inv := by
    have : D.op.Quasicategory := quasicategory_op
    have : (PresheafAmbient.presheaves.{u, u + 1} C).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.inv))
  have hAdj' : IsQuasicategoryLeftAdjoint (e.inv ≫ L) (R ≫ e.hom) :=
    hAdj.of_endpointIso e.symm (Iso.refl X) (by simp) (by simp)
  have hR' : SimplicialMap.IsFullyFaithful (R ≫ e.hom) :=
    SimplicialMap.IsFullyFaithful.comp hR ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1
  have hColim (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ D) :
      ∃ c, IsInfinityColimit d c := SiteSheaves.presheaves_exists_colimit (C := C) d
  refine ⟨fun K _ ↦ hAdj'.hasUniversalColimitsOfShape_of_leftExact hR' (he.comp hL) (hColim K)
    (functorSpaces_hasSmallUniversalColimits _ K), fun K _ d ↦ ?_⟩
  obtain ⟨c, hc⟩ := hColim K (d ≫ R ≫ e.hom)
  obtain ⟨-, -, -, E, -, -, -, hq, hcol⟩ := hAdj'.localizationColimit hR' d _
    (simplicialUndercategoryVertexEquiv _ c).property
    ((isInfinityColimit_iff_isColimitDiagram _ c).1 hc)
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨_, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- **HTT Lemma 6.2.4.4 for an ∞-topos.** Let `f : C ⟶ X` be a fully faithful left exact functor
from a small ∞-category with pullbacks to an ∞-topos with disjoint coproducts. If `f` carries `q`
to a coproduct diagram, then every sheaf for the canonical topology carries `q` to a limit
diagram. -/
theorem IsInfinityTopos.isLimitDiagram_of_isCoproductDiagram_comp {C : SSet.{u}} [C.Quasicategory]
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ X) (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : IsLeftExact f) (hfull : SimplicialMap.IsFullyFaithful f)
    {A : Type (u + 1)} [Small.{u} A]
    (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C) (hq : IsCoproductDiagram (q ≫ f))
    {F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u}}
    (hF : functionSpaceVertexEquiv _ _ F ∈ (SiteSheaves.sheavesOnSite
      (SiteSheaves.smallCanonicalTopology f hC hf.isPullbackSquare_comp hX.smallColimits_universal.1
        hX.smallColimits_universal.2)).obj (op ⦋0⦌)) :
    IsLimitDiagram (liftedOppositeCone q ≫ F) :=
  SiteSheaves.isLimitDiagram_of_isCoproductDiagram_comp f hC _ _ _ hfull hDis q hq hF

end

end HigherToposTheory
