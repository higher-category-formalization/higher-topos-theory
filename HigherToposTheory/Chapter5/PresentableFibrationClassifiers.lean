module

public import HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
public import HigherToposTheory.Chapter5.PresentableFibrations
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.UniversalColimitsUnconditional
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# Presentable fibrations and functors to `Pr^L` and `Pr^R`

This file treats
[HTT Proposition 5.5.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485) (April 9, 2017,
printed p. 467, PDF p. 485).

* Part (2), `ClassifiesCocartesianFibration.isPresentableFibration_iff_factorsThrough_prL`: a
  coCartesian fibration `p : X ⟶ S` that is classified by `χ : S ⟶ Ĉat_∞` is presentable if and
  only if `χ` factors through `Pr^L`.
* Part (1) needs the adjoint functor theorem for limits, HTT Corollary 5.5.2.9 (2), which is an
  explicit hypothesis of
  `ClassifiesCartesianFibration.isPresentableFibration_iff_of_adjointFunctorTheorem`. Without it,
  `ClassifiesCartesianFibration.factorsThrough_prRAt_iff` describes the Cartesian fibrations
  classified by functors to `Pr^R`.
* Towards HTT Corollary 5.5.3.4,
  `PresentableFibrations.IsPresentableFibration.exists_classifier_prL`: a presentable fibration
  over `S` is classified by a functor `S ⟶ Pr^L`, unique up to homotopy of functors to `Pr^L`.

## The functor that classifies a coCartesian fibration

HTT Definition 3.3.2.2 says that `χ` classifies the coCartesian fibration `p` if `χᵒᵖ` classifies
the Cartesian fibration `pᵒᵖ`. Read literally, the value of `χ` at `s` is then the opposite of the
fiber of `p` at `s`, and Proposition 5.5.3.3 (2) is false (this failure is not formalized).
`ClassifiesCocartesianFibration` contains the correction: `(r ∘ χ)ᵒᵖ` classifies `pᵒᵖ`, where
`r : Ĉat_∞ ⟶ Ĉat_∞` is the functor `C ↦ Cᵒᵖ` (`catInfinityOpposite`). Then `χ` sends an
edge `e` to a functor equivalent to the pushforward of `p` along `e`
(`ClassifiesCocartesianFibration.areEquivalentFunctors`).

## Method

`p` is presentable if and only if its fibers are presentable and every pushforward functor has a
right adjoint. By the adjoint functor theorem the last condition says that the pushforward functors
preserve small colimits. By the comparison of edges with pushforward functors, this says that the
edges of `χ` lie in `Pr^L`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Associated functors of the opposite fibration -/

section Opposite

private theorem intervalFace_naturality {K K' : SSet.{u}} (k : K ⟶ K') (i : Fin 2) :
    IntervalCorrespondence.intervalFace K i ≫ k ▷ (Δ[1] : SSet.{u}) =
      k ≫ IntervalCorrespondence.intervalFace K' i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]

private theorem intervalEdge_naturality {K K' : SSet.{u}} (k : K ⟶ K') (x : K _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ k ▷ (Δ[1] : SSet.{u}) =
      IntervalCorrespondence.intervalEdge (k.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · simp [IntervalCorrespondence.intervalEdge]

/-- An isomorphism of correspondences carries associated functors to associated functors. -/
private theorem exists_isAssociatedRight_of_iso {C D C' D' : SSet.{u}}
    (M : IntervalCorrespondence C D) (M' : IntervalCorrespondence C' D')
    [IsIso M.source] [IsIso M.target] [IsIso M'.source] [IsIso M'.target]
    (φ : M.total ≅ M'.total) (hφ : φ.hom ≫ M'.projection = M.projection) {g : D ⟶ C}
    (hg : M.IsAssociatedRight g) :
    ∃ (c : C ≅ C') (d : D ≅ D'), M'.IsAssociatedRight (d.inv ≫ g ≫ c.hom) := by
  have hφ' : φ.inv ≫ M.projection = M'.projection := by rw [Iso.inv_comp_eq, hφ]
  let fib (i : Fin 2) : correspondenceFiber M.projection i ≅ correspondenceFiber M'.projection i :=
    asIso (pullback.map _ _ _ _ φ.hom (𝟙 _) (𝟙 _) (by simp [hφ]) (by simp))
  have hfib (i : Fin 2) : (fib i).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ.hom :=
    pullback.lift_fst _ _ _
  let c : C ≅ C' := asIso M.source ≪≫ fib 0 ≪≫ (asIso M'.source).symm
  let d : D ≅ D' := asIso M.target ≪≫ fib 1 ≪≫ (asIso M'.target).symm
  have hc : c.hom ≫ M'.sourceInclusion = M.sourceInclusion ≫ φ.hom := by
    simp [c, hfib]
  have hd : d.hom ≫ M'.targetInclusion = M.targetInclusion ≫ φ.hom := by
    simp [d, hfib]
  obtain ⟨G, hG⟩ := hg
  refine ⟨c, d, ⟨⟨d.inv ▷ _ ≫ G.hom ≫ φ.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩⟩
  · rw [Category.assoc, Category.assoc, hφ, G.over, whiskerRight_snd]
  · rw [← Category.assoc, intervalFace_naturality, Category.assoc, ← Category.assoc _ G.hom,
      G.atSource]
    simp only [Category.assoc, hc]
  · rw [← Category.assoc, intervalFace_naturality, Category.assoc, ← Category.assoc _ G.hom,
      G.atTarget, ← hd, Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, intervalEdge_naturality, ← Category.assoc]
    have pb : IsPullback φ.inv M'.projection M.projection (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hφ']⟩
    apply isCartesianEdge_of_isPullback pb
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hG _

private abbrev oppositeEdge {S : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ S) : Δ[1] ⟶ S.op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e

/-- The pushforward functor of a coCartesian fibration along an edge is, up to equivalence and
passage to opposites, the pullback functor of the opposite Cartesian fibration. -/
private theorem exists_isAssociatedRight_op {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ S) {g : pullback p (edgeEndpointPoint e 0) ⟶
      pullback p (edgeEndpointPoint e 1)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g) :
    ∃ g' : pullback (opFunctor.map p) (edgeEndpointPoint (oppositeEdge e) 1) ⟶
        pullback (opFunctor.map p) (edgeEndpointPoint (oppositeEdge e) 0),
      (IntervalCorrespondence.ofEdge (opFunctor.map p) (oppositeEdge e)).IsAssociatedRight g' ∧
        AreEquivalentFunctors g' (opFunctor.map g) := by
  let : opFunctor.IsEquivalence := opEquivalence.isEquivalence_functor
  let M := IntervalCorrespondence.ofEdge p e
  let M' := IntervalCorrespondence.ofEdge (opFunctor.map p) (oppositeEdge e)
  let pb : IsPullback (opFunctor.map (pullback.fst p e))
      (opFunctor.map (pullback.snd p e) ≫ (stdSimplex.opIso ⦋1⦌).hom)
      (opFunctor.map p) (oppositeEdge e) :=
    ((IsPullback.of_hasPullback p e).map opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋1⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [oppositeEdge])
  have h₀ : IsIso M.source := (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).isIso_inv
  have h₁ : IsIso M.target := (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).isIso_inv
  have : IsIso M'.source := (SimplicialCorrespondence.edgeEndpointFiberIso _ _ 0).isIso_inv
  have : IsIso M'.target := (SimplicialCorrespondence.edgeEndpointFiberIso _ _ 1).isIso_inv
  have : IsIso M.opposite.source := IsIso.comp_isIso' (Functor.map_isIso opFunctor M.target)
    (IntervalCorrespondence.oppositeFiberIso M.projection 1).isIso_hom
  have : IsIso M.opposite.target := IsIso.comp_isIso' (Functor.map_isIso opFunctor M.source)
    (IntervalCorrespondence.oppositeFiberIso M.projection 0).isIso_hom
  obtain ⟨c, d, h⟩ := exists_isAssociatedRight_of_iso M.opposite M' pb.isoPullback
    pb.isoPullback_hom_snd ((M.isAssociatedRight_opposite_iff g).2 hg)
  exact ⟨_, h, .of_iso d.symm c.symm (by simp)⟩

end Opposite

/-! ### Functors that classify coCartesian fibrations -/

/-- The functor `Sᵒᵖ → Cat∞ᵒᵖ` obtained from `χ : S → Cat∞` by composition with the opposite
functor of `Cat∞` and passage to opposites. -/
@[expose] def oppositeClassifier {S : SSet.{v}}
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) :
    (SSet.uliftFunctor.{v + 1, v}).obj S.op ⟶ ambientOppositeCatInfinity.{v} :=
  opFunctor.map (χ ≫ catInfinityOpposite) ≫ catInfinity.oppositeIso.hom

/-- A functor `χ : S → Cat∞` classifies a coCartesian fibration. -/
@[expose] def ClassifiesCocartesianFibration {X S : SSet.{v}} (p : X ⟶ S)
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) : Prop :=
  IsCocartesianFibration p ∧
    ClassifiesCartesianFibration (S := S.op) (opFunctor.map p) (oppositeClassifier χ)

/-- The edge of `Cat∞` that `χ` assigns to an edge of `S`. -/
abbrev classifierEdge {S : SSet.{v}} (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v})
    (e : (Δ[1] : SSet.{v}) ⟶ S) : (Δ[1] : SSet.{v + 1}) ⟶ catInfinity.{v} :=
  ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e) ≫ χ

private theorem classifierEdge_opposite {S : SSet.{v}}
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map (oppositeEdge e)) ≫
        oppositeClassifier χ =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (classifierEdge χ e ≫ catInfinityOpposite) ≫
        catInfinity.oppositeIso.hom := by
  have h : (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{v + 1, v}).map (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (uliftStdIso.{v, v + 1} ⦋1⦌).inv := by
    ext n x
    rfl
  let ι := (uliftStdIso.{v, v + 1} ⦋1⦌).inv
  change (ι ≫ (SSet.uliftFunctor.{v + 1, v}).map ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e)) ≫
    opFunctor.map (χ ≫ catInfinityOpposite) ≫ catInfinity.oppositeIso.hom = _
  rw [Functor.map_comp, ← Category.assoc ι, h]
  change (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map ι) ≫
    opFunctor.map ((SSet.uliftFunctor.{v + 1, v}).map e)) ≫ _ = _
  simp only [classifierEdge, Functor.map_comp, Category.assoc]
  rfl

/-- Let `χ` classify a coCartesian fibration `p`, and let `F` be the functor that `χ` assigns to
an edge `e` of the base. Every pushforward functor of `p` along `e` is equivalent to `F`. -/
theorem ClassifiesCocartesianFibration.areEquivalentFunctors {X S : SSet.{v}} {p : X ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hχ : ClassifiesCocartesianFibration p χ) (e : (Δ[1] : SSet.{v}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g)
    {C D : SmallQuasicategory.{v}} {F : C.1 ⟶ D.1} (hF : classifierEdge χ e = catInfinityEdgeOf F) :
    AreEquivalentFunctors g F := by
  have := C.2
  have := D.2
  have hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  have hp' : InnerFibration (opFunctor.map p) := hχ.2.1.innerFibration
  have (t : (Δ[0] : SSet.{v}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  have (t : (Δ[0] : SSet.{v}) ⟶ S.op) : (pullback (opFunctor.map p) t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ t)
  have (A : SSet.{v}) [A.Quasicategory] : A.op.Quasicategory := quasicategory_op
  have (A : SSet.{v}) [A.Quasicategory] :
      ((SSet.uliftFunctor.{v + 1, v}).obj A).Quasicategory :=
    (quasicategory_ulift_iff A).2 inferInstance
  obtain ⟨g', hg', hgg'⟩ := exists_isAssociatedRight_op p e hg
  obtain ⟨F', hF'⟩ := exists_eq_catInfinityEdgeOf (classifierEdge χ e ≫ catInfinityOpposite) rfl rfl
  have hFF' : AreEquivalentFunctors F' (opFunctor.map F) := .of_opposite
    ((congrArg (· ≫ catInfinityOpposite) hF).symm.trans hF')
  have := (catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
    classifierEdge χ e ≫ catInfinityOpposite))).2
  have := (catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
    classifierEdge χ e ≫ catInfinityOpposite))).2
  let E := ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
    (SSet.uliftFunctor.{v + 1, v}).map (oppositeEdge e)) ≫ oppositeClassifier χ
  have := (ambientOppositeEdgeSource E).2
  have := (ambientOppositeEdgeTarget E).2
  have hE : AreEquivalentFunctors (ambientOppositeEdgeFunctor E) F' := by
    have h := areEquivalentFunctors_ambientOppositeEdgeFunctor F'
    rwa [← hF', ← classifierEdge_opposite] at h
  obtain ⟨A₁, A₀, _, _, h, a₁, a₀, b₁, b₀, ha₁, ha₀, hb₁, hb₀, ha, hb⟩ :=
    hχ.2.exists_edgePullback_cospan (oppositeEdge e) g' hg'
  have h₁ : AreEquivalentFunctors g' (ambientOppositeEdgeFunctor E) :=
    .of_ulift (.of_cospan ⟨a₁, a₀, ha₁, ha₀, ha.symm⟩ ⟨b₁, b₀, hb₁, hb₀, hb.symm⟩)
  exact .of_op (hgg'.symm.trans (h₁.trans (hE.trans hFF')))

/-! ### Functors to the subcategory of presentable ∞-categories -/

/-- A functor to `Cat∞` factors through a subcategory. -/
abbrev FactorsThroughSubcategory {T : SSet.{v + 1}} (χ : T ⟶ catInfinity.{v})
    (A : (catInfinity.{v}).Subcomplex) : Prop :=
  ∃ χ' : T ⟶ (A : SSet.{v + 1}), χ' ≫ A.ι = χ

private theorem mem_edge_of_factorsThrough {T : SSet.{v + 1}} {χ : T ⟶ catInfinity.{v}}
    {A : (catInfinity.{v}).Subcomplex} (h : FactorsThroughSubcategory χ A)
    (e : (Δ[1] : SSet.{v + 1}) ⟶ T) :
    SSet.yonedaEquiv (e ≫ χ) ∈ A.obj (op ⦋1⦌) := by
  obtain ⟨χ', rfl⟩ := h
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  exact (SSet.yonedaEquiv (e ≫ χ')).2

private theorem exists_liftEdge {S : SSet.{v}}
    (e : (Δ[1] : SSet.{v + 1}) ⟶ (SSet.uliftFunctor.{v + 1, v}).obj S) :
    ∃ e₀ : (Δ[1] : SSet.{v}) ⟶ S,
      (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e₀ = e := by
  obtain ⟨e₀, h⟩ := fullyFaithfulSSetULift.map_surjective ((uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ e)
  exact ⟨e₀, by rw [h, Iso.inv_hom_id_assoc]⟩

private theorem simplex_edge {T : SSet.{v + 1}} (χ : T ⟶ catInfinity.{v}) {n : SimplexCategoryᵒᵖ}
    (t : T.obj n) {k : SimplexCategory} (θ : k ⟶ n.unop) :
    stdSimplex.map θ ≫ SSet.yonedaEquiv.symm (χ.app n t) =
      (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm t) ≫ χ := by
  rw [Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private theorem edgeSource_degenerate {n : SimplexCategory} (i : ⦋0⦌ ⟶ n)
    (s : stdSimplex.obj n ⟶ catInfinity.{v}) :
    catInfinityEdgeSource (stdSimplex.map (SimplexCategory.σ 0 ≫ i) ≫ s) =
      catInfinityVertex (stdSimplex.map i ≫ s) := by
  change catInfinityVertex (edgeEndpointPoint _ 0) = _
  rw [edgeEndpointPoint_zero]
  change catInfinityVertex (stdSimplex.map (SimplexCategory.δ 1) ≫ _) = _
  rw [← Category.assoc, ← stdSimplex.map_comp, ← Category.assoc,
    Subsingleton.elim (SimplexCategory.δ 1 ≫ SimplexCategory.σ 0) (𝟙 ⦋0⦌), Category.id_comp]

/-- A functor factors through `Pr^L` if and only if the values on all edges lie in `Pr^L`. -/
private theorem factorsThrough_prLAt_iff_edge {T : SSet.{max u v + 1}}
    (χ : T ⟶ catInfinity.{max u v}) :
    FactorsThroughSubcategory χ prLAt.{u, v} ↔ ∀ e : (Δ[1] : SSet.{max u v + 1}) ⟶ T,
      SSet.yonedaEquiv (e ≫ χ) ∈ prLAt.{u, v}.obj (op ⦋1⦌) := by
  refine ⟨fun h e ↦ mem_edge_of_factorsThrough h _, fun h ↦ ?_⟩
  refine ⟨SSet.Subcomplex.lift χ ?_, SSet.Subcomplex.lift_ι _ _⟩
  rintro n _ ⟨t, rfl⟩
  have key (θ : ⦋1⦌ ⟶ n.unop) := (mem_prLAt_obj_one_iff.{u, v}
    (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm (χ.app n t))).1 (by
      rw [simplex_edge]
      exact h _)
  exact ⟨fun i ↦ edgeSource_degenerate i _ ▸ (key (SimplexCategory.σ 0 ≫ i)).1,
    fun θ ↦ (key θ).2.2⟩

/-- A functor factors through `Pr^R` if and only if the values on all edges lie in `Pr^R`. -/
private theorem factorsThrough_prRAt_iff_edge {T : SSet.{max u v + 1}}
    (χ : T ⟶ catInfinity.{max u v}) :
    FactorsThroughSubcategory χ prRAt.{u, v} ↔ ∀ e : (Δ[1] : SSet.{max u v + 1}) ⟶ T,
      SSet.yonedaEquiv (e ≫ χ) ∈ prRAt.{u, v}.obj (op ⦋1⦌) := by
  refine ⟨fun h e ↦ mem_edge_of_factorsThrough h _, fun h ↦ ?_⟩
  refine ⟨SSet.Subcomplex.lift χ ?_, SSet.Subcomplex.lift_ι _ _⟩
  rintro n _ ⟨t, rfl⟩
  have key (θ : ⦋1⦌ ⟶ n.unop) := (mem_prRAt_obj_one_iff.{u, v}
    (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm (χ.app n t))).1 (by
      rw [simplex_edge]
      exact h _)
  exact ⟨fun i ↦ edgeSource_degenerate i _ ▸ (key (SimplexCategory.σ 0 ≫ i)).1,
    fun θ ↦ (key θ).2.2⟩

private theorem areHomotopic_coherentIso {K : SSet.{u}} (f g : K ⟶ coherentIso.{u}) :
    AreHomotopic f g := by
  have := coherentIso_kanComplex.{u}
  obtain ⟨z, H, h₀, h₁⟩ := exists_coherentIsoHomotopy_const_of_isWeaklyContractible
    coherentIso_isWeaklyContractible (𝟙 coherentIso.{u})
  have h : AreHomotopic (SSet.const z) (𝟙 coherentIso.{u}) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder H h₀ h₁)
  have key (f : K ⟶ coherentIso.{u}) : AreHomotopic (SSet.const z) f := by
    simpa only [SSet.comp_const, Category.comp_id] using h.comp_left f
  exact (key f).symm.trans (key g)

/-- Two maps to a cylinder on `coherentIso` with the same first component become homotopic in every
∞-category. -/
private theorem areHomotopic_comp_coherentCylinder {K T C : SSet.{u}} [C.Quasicategory]
    (H : T ⊗ coherentIso.{u} ⟶ C) (a : K ⟶ T) (f g : K ⟶ coherentIso.{u}) :
    AreHomotopic (lift a f ≫ H) (lift a g ≫ H) := by
  have := coherentIso_kanComplex.{u}
  obtain ⟨G, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_coherentIso f g))
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder (lift (fst _ _ ≫ a) G ≫ H) ?_ ?_)
  · rw [← Category.assoc, comp_lift, lift_fst_assoc, Category.id_comp, h₀]
  · rw [← Category.assoc, comp_lift, lift_fst_assoc, Category.id_comp, h₁]

/-- Functors to `Pr^L` are homotopic if they are homotopic as functors to `Cat∞`. -/
theorem areHomotopic_of_comp_prLAt_ι {T : SSet.{max u v + 1}}
    {f g : T ⟶ (prLAt.{u, v} : SSet.{max u v + 1})}
    (h : AreHomotopic (f ≫ prLAt.{u, v}.ι) (g ≫ prLAt.{u, v}.ι)) : AreHomotopic f g := by
  obtain ⟨H, h₀, h₁⟩ :=
    exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hH : FactorsThroughSubcategory H prLAt.{u, v} := by
    refine (factorsThrough_prLAt_iff_edge H).2 fun e ↦ ?_
    let e₀ : (Δ[1] : SSet.{max u v + 1}) ⟶ T ⊗ coherentIso :=
      lift (e ≫ fst _ _) (SSet.const coherentIso.x₀)
    have he₀ : e₀ ≫ H = (e ≫ fst _ _) ≫ f ≫ prLAt.{u, v}.ι := by
      rw [← h₀, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    have hhom : AreHomotopic (e ≫ H) (e₀ ≫ H) := by
      have he : lift (e ≫ fst _ _) (e ≫ snd _ _) = e := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      have h := areHomotopic_comp_coherentCylinder H (e ≫ fst _ _) (e ≫ snd _ _)
        (SSet.const coherentIso.x₀)
      rwa [he] at h
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{max u v}) (F : C.1 ⟶ D.1),
      e ≫ H = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    obtain ⟨C', D', F', hF'⟩ : ∃ (C D : SmallQuasicategory.{max u v}) (F : C.1 ⟶ D.1),
      e₀ ≫ H = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have hFF : AreEquivalentFunctors F F' :=
      .of_catInfinityEdgeOf_areHomotopic (by rwa [← hF, ← hF'])
    have := C.2
    have := D.2
    have := C'.2
    have := D'.2
    have hmem : SSet.yonedaEquiv (e₀ ≫ H) ∈ prLAt.{u, v}.obj (op ⦋1⦌) := by
      rw [he₀]
      exact mem_edge_of_factorsThrough ⟨f, rfl⟩ _
    obtain ⟨a, b, ha, hb, -⟩ := id hFF
    rw [hF', mem_prLAt_edgeEquiv_symm_iff.{u, v} F'] at hmem
    rw [hF, mem_prLAt_edgeEquiv_symm_iff.{u, v} F, hFF.preservesSmallColimits_iff.{u},
      isPresentableQuasicategory_iff_of_categoricalEquivalences ha,
      isPresentableQuasicategory_iff_of_categoricalEquivalences hb]
    exact hmem
  obtain ⟨H', rfl⟩ := hH
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_)
  · rw [← cancel_mono (prLAt.{u, v}).ι, Category.assoc, h₀]
  · rw [← cancel_mono (prLAt.{u, v}).ι, Category.assoc, h₁]

open PresentableFibrations

/-- Let `χ` classify a coCartesian fibration `p`. Then `χ` factors through `Pr^L` if and only if
the fibers of `p` are presentable and the pushforward functors preserve small colimits. -/
theorem ClassifiesCocartesianFibration.factorsThrough_prLAt_iff {X S : SSet.{max u v}} {p : X ⟶ S}
    {χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj S ⟶ catInfinity.{max u v}}
    (hχ : ClassifiesCocartesianFibration p χ) :
    FactorsThroughSubcategory χ prLAt.{u, v} ↔
      (∀ s : S _⦋0⦌, IsPresentableQuasicategory.{u, max u v} (strictFiber p s)) ∧
        ∀ (e : (Δ[1] : SSet.{max u v}) ⟶ S) g,
          (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g →
            PresheafAmbient.PreservesSmallColimits.{u, max u v} g := by
  have hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  have (t : (Δ[0] : SSet.{max u v}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  have key (e : (Δ[1] : SSet.{max u v}) ⟶ S)
      (g : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1))
      (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g) :
      SSet.yonedaEquiv (classifierEdge χ e) ∈ prLAt.{u, v}.obj (op ⦋1⦌) ↔
        IsPresentableQuasicategory.{u, max u v} (pullback p (edgeEndpointPoint e 0)) ∧
        IsPresentableQuasicategory.{u, max u v} (pullback p (edgeEndpointPoint e 1)) ∧
        PresheafAmbient.PreservesSmallColimits.{u, max u v} g := by
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{max u v}) (F : C.1 ⟶ D.1),
      classifierEdge χ e = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have h := hχ.areEquivalentFunctors e hg hF
    have := C.2
    have := D.2
    obtain ⟨a, b, ha, hb, hab⟩ := id h
    rw [hF, mem_prLAt_edgeEquiv_symm_iff.{u, v} F, ← h.preservesSmallColimits_iff.{u},
      ← isPresentableQuasicategory_iff_of_categoricalEquivalences ha,
      ← isPresentableQuasicategory_iff_of_categoricalEquivalences hb]
  have exists_g (e : (Δ[1] : SSet.{max u v}) ⟶ S) :
      ∃ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g :=
    (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1)
  rw [factorsThrough_prLAt_iff_edge]
  constructor
  · refine fun h ↦ ⟨fun s ↦ ?_, fun e g hg ↦ ((key e g hg).1 (h _)).2.2⟩
    obtain ⟨g, hg⟩ := exists_g (SSet.const s)
    have h₀ := ((key _ g hg).1 (h _)).1
    rwa [edgeEndpointPoint_zero, SSet.comp_const] at h₀
  · intro h e'
    obtain ⟨e, rfl⟩ := exists_liftEdge e'
    obtain ⟨g, hg⟩ := exists_g e
    exact (key e g hg).2 ⟨h.1 _, h.1 _, h.2 e g hg⟩

private theorem areHomotopic_of_op {T C : SSet.{u}} [C.Quasicategory] {f g : T ⟶ C}
    (h : AreHomotopic (opFunctor.map f) (opFunctor.map g)) : AreHomotopic f g := by
  have : C.op.Quasicategory := quasicategory_op
  have h' := (h.op.comp_left (opFunctorCompOpFunctorIso.inv.app T)).comp_right
    (opFunctorCompOpFunctorIso.hom.app C)
  have key (f : T ⟶ C) : (opFunctorCompOpFunctorIso.inv.app T ≫
      opFunctor.map (opFunctor.map f)) ≫ opFunctorCompOpFunctorIso.hom.app C = f := rfl
  rwa [key, key] at h'

private theorem areHomotopic_of_comp_iso {T C D : SSet.{u}} (i : C ≅ D) {f g : T ⟶ C}
    (h : AreHomotopic (f ≫ i.hom) (g ≫ i.hom)) : AreHomotopic f g := by
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.comp_right i.inv

/-- Every functor to `Cat∞ᵒᵖ` is homotopic to the opposite of `T → Cat∞ → Cat∞`, where the second
functor is `C ↦ Cᵒᵖ`. -/
private theorem exists_areHomotopic_opposite {T : SSet.{v + 1}}
    (χ' : T.op ⟶ ambientOppositeCatInfinity.{v}) : ∃ χ : T ⟶ catInfinity.{v},
      AreHomotopic χ' (opFunctor.map (χ ≫ catInfinityOpposite) ≫ catInfinity.oppositeIso.hom) := by
  obtain ⟨ψ, hψ⟩ := opEquivalence.functor.map_surjective (χ' ≫ catInfinity.oppositeIso.inv)
  obtain ⟨s, -, hs⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    catInfinityOpposite_equivalence.{v}
  replace hs := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs).comp_left ψ
  rw [Category.comp_id, ← Category.assoc] at hs
  refine ⟨ψ ≫ s, ?_⟩
  have h := hs.op.symm.comp_right catInfinity.oppositeIso.hom
  have hψ' : opFunctor.map ψ ≫ catInfinity.oppositeIso.hom = χ' := by
    have h : opFunctor.map ψ = χ' ≫ catInfinity.oppositeIso.inv := hψ
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rwa [hψ'] at h

private theorem areHomotopic_oppositeClassifier_iff {S : SSet.{v}}
    {χ₀ χ₁ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}} :
    AreHomotopic (oppositeClassifier χ₀) (oppositeClassifier χ₁) ↔ AreHomotopic χ₀ χ₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_right catInfinityOpposite).op.comp_right _⟩
  obtain ⟨s, hs, -⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    catInfinityOpposite_equivalence.{v}
  replace hs := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs
  have h₁ : AreHomotopic (opFunctor.map (χ₀ ≫ catInfinityOpposite))
      (opFunctor.map (χ₁ ≫ catInfinityOpposite)) :=
    areHomotopic_of_comp_iso catInfinity.oppositeIso h
  have h₂ := areHomotopic_of_op h₁
  have key (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) :
      AreHomotopic ((χ ≫ catInfinityOpposite) ≫ s) χ := by
    simpa only [Category.assoc, Category.comp_id] using hs.comp_left χ
  exact (key χ₀).symm.trans ((h₂.comp_right s).trans (key χ₁))

/-- A functor homotopic to a functor that classifies a coCartesian fibration classifies it too. -/
theorem ClassifiesCocartesianFibration.of_areHomotopic {X S : SSet.{v}} {p : X ⟶ S}
    {χ₀ χ₁ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (h₀ : ClassifiesCocartesianFibration p χ₀) (h : AreHomotopic χ₀ χ₁) :
    ClassifiesCocartesianFibration p χ₁ :=
  ⟨h₀.1, h₀.2.of_areHomotopic (areHomotopic_oppositeClassifier_iff.2 h)⟩

/-- The functor that classifies a coCartesian fibration is unique up to homotopy. -/
theorem ClassifiesCocartesianFibration.areHomotopic {X S : SSet.{v}} {p : X ⟶ S}
    {χ₀ χ₁ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (h₀ : ClassifiesCocartesianFibration p χ₀) (h₁ : ClassifiesCocartesianFibration p χ₁) :
    AreHomotopic χ₀ χ₁ :=
  areHomotopic_oppositeClassifier_iff.1 (h₀.2.areHomotopic h₁.2)

/-- Every coCartesian fibration is classified by a functor to `Cat∞`. -/
theorem exists_classifiesCocartesianFibration {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) :
    ∃ χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v},
      ClassifiesCocartesianFibration p χ := by
  obtain ⟨χ', hχ'⟩ := exists_classifiesCartesianFibration (p := opFunctor.map p) hp
  obtain ⟨χ, hχ⟩ : ∃ χ, AreHomotopic χ' (oppositeClassifier (S := S) χ) :=
    exists_areHomotopic_opposite (T := (SSet.uliftFunctor.{v + 1, v}).obj S) χ'
  exact ⟨χ, hp, hχ'.of_areHomotopic hχ⟩

/-- **HTT Proposition 5.5.3.3 (2).** Let `χ : S ⟶ Ĉat_∞` classify a coCartesian fibration `p`. Then
`p` is a presentable fibration if and only if `χ` factors through `Pr^L`. -/
theorem ClassifiesCocartesianFibration.isPresentableFibration_iff_factorsThrough_prL
    {X S : SSet.{u + 1}} {p : X ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj S ⟶ largeCatInfinity.{u}}
    (hχ : ClassifiesCocartesianFibration p χ) :
    IsPresentableFibration.{u, u + 1} p ↔ FactorsThroughSubcategory χ prL.{u} := by
  have hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  have (t : (Δ[0] : SSet.{u + 1}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  refine (isPresentableFibration_iff_of_cocartesian_associatedLeft_hasRightAdjoint hχ.1).trans
    (Iff.trans ?_ hχ.factorsThrough_prLAt_iff.{u, u + 1}.symm)
  refine and_congr_right fun h ↦ forall₃_congr fun e g hg ↦ ⟨fun ⟨g', hg'⟩ ↦
    preservesSmallColimits_of_isQuasicategoryLeftAdjoint hg', fun hg' ↦ ?_⟩
  exact ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable (h _) (h _).1.1 hg'

/-- Every presentable fibration is classified, as a coCartesian fibration, by a functor to `Pr^L`,
and this functor is unique up to homotopy of functors to `Pr^L`. -/
theorem PresentableFibrations.IsPresentableFibration.exists_classifier_prL
    {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, u + 1} p) :
    ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj S ⟶ (prL.{u} : SSet.{u + 2}),
      ClassifiesCocartesianFibration p (χ ≫ prL.{u}.ι) ∧
        ∀ χ' : (SSet.uliftFunctor.{u + 2, u + 1}).obj S ⟶ (prL.{u} : SSet.{u + 2}),
          ClassifiesCocartesianFibration p (χ' ≫ prL.{u}.ι) ↔ AreHomotopic χ χ' := by
  obtain ⟨χ, hχ⟩ := exists_classifiesCocartesianFibration hp.isCocartesian
  obtain ⟨χ, rfl⟩ := hχ.isPresentableFibration_iff_factorsThrough_prL.1 hp
  exact ⟨χ, hχ, fun χ' ↦ ⟨fun h ↦ areHomotopic_of_comp_prLAt_ι.{u, u + 1} (hχ.areHomotopic h),
    fun h ↦ hχ.of_areHomotopic (h.comp_right _)⟩⟩

/-! ### Cartesian fibrations -/

private theorem oppositeEdge_oppositeEdge {T : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ T) :
    oppositeEdge (oppositeEdge e) = e ≫ opFunctorCompOpFunctorIso.inv.app T := by
  have h : (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
      opFunctorCompOpFunctorIso.inv.app Δ[1] := by
    ext ⟨⟨n⟩⟩ x
    apply stdSimplex.ext
    intro i
    change ((x : Δ[1] _⦋n⦌) i.rev.rev).rev.rev = (x : Δ[1] _⦋n⦌) i
    rw [Fin.rev_rev, Fin.rev_rev]
  rw [oppositeEdge, oppositeEdge, Functor.map_comp, ← Category.assoc, h]
  exact (opFunctorCompOpFunctorIso.inv.naturality e).symm

/-- The functor `T → Cat∞ᵒᵖ` obtained from `χ : Tᵒᵖ → Cat∞` by passage to opposites. -/
@[expose] def oppositeOfClassifier {T : SSet.{v + 1}} (χ : T.op ⟶ catInfinity.{v}) :
    T ⟶ ambientOppositeCatInfinity.{v} :=
  opFunctorCompOpFunctorIso.inv.app T ≫ opFunctor.map χ ≫ catInfinity.oppositeIso.hom

private theorem oppositeOfClassifier_edge {T : SSet.{v + 1}} (χ : T.op ⟶ catInfinity.{v})
    (e : (Δ[1] : SSet.{v + 1}) ⟶ T) :
    e ≫ oppositeOfClassifier χ =
      oppositeEdge (oppositeEdge e ≫ χ) ≫ catInfinity.oppositeIso.hom := by
  have h := oppositeEdge_oppositeEdge e
  rw [oppositeOfClassifier]
  calc _ = (e ≫ opFunctorCompOpFunctorIso.inv.app T) ≫
        opFunctor.map χ ≫ catInfinity.oppositeIso.hom := (Category.assoc _ _ _).symm
    _ = _ := by
      rw [← h]
      simp only [oppositeEdge, Functor.map_comp, Category.assoc]

/-- The functor `S → Cat∞ᵒᵖ` obtained from `χ : Sᵒᵖ → Cat∞` by passage to opposites. -/
abbrev cartesianClassifier {S : SSet.{v}}
    (χ : ((SSet.uliftFunctor.{v + 1, v}).obj S).op ⟶ catInfinity.{v}) :
    (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v} :=
  oppositeOfClassifier χ

/-- The value of `χ : Sᵒᵖ → Cat∞` at an edge of `S`, seen as an edge of `Sᵒᵖ`. -/
private abbrev oppositeClassifierEdge {S : SSet.{v}}
    (χ : ((SSet.uliftFunctor.{v + 1, v}).obj S).op ⟶ catInfinity.{v})
    (e : (Δ[1] : SSet.{v}) ⟶ S) : (Δ[1] : SSet.{v + 1}) ⟶ catInfinity.{v} :=
  oppositeEdge ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e) ≫ χ

/-- Let `χ : Sᵒᵖ → Cat∞` classify a Cartesian fibration `p`, and let `F` be the functor that `χ`
assigns to an edge `e` of `S`. Every pullback functor of `p` along `e` is equivalent to `F`. -/
private theorem ClassifiesCartesianFibration.areEquivalentFunctors {X S : SSet.{v}} {p : X ⟶ S}
    {χ : ((SSet.uliftFunctor.{v + 1, v}).obj S).op ⟶ catInfinity.{v}}
    (hχ : ClassifiesCartesianFibration p (cartesianClassifier χ)) (e : (Δ[1] : SSet.{v}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g)
    {C D : SmallQuasicategory.{v}} {F : C.1 ⟶ D.1}
    (hF : oppositeClassifierEdge χ e = catInfinityEdgeOf F) : AreEquivalentFunctors g F := by
  have hp : InnerFibration p := hχ.1.innerFibration
  have := C.2
  have := D.2
  have (t : (Δ[0] : SSet.{v}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  have (A : SSet.{v}) [A.Quasicategory] :
      ((SSet.uliftFunctor.{v + 1, v}).obj A).Quasicategory :=
    (quasicategory_ulift_iff A).2 inferInstance
  let E := ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
    (SSet.uliftFunctor.{v + 1, v}).map e) ≫ cartesianClassifier χ
  have := (ambientOppositeEdgeSource E).2
  have := (ambientOppositeEdgeTarget E).2
  have hE : AreEquivalentFunctors (ambientOppositeEdgeFunctor E) F := by
    have h := areEquivalentFunctors_ambientOppositeEdgeFunctor F
    rw [← hF] at h
    rwa [← Category.assoc, ← oppositeOfClassifier_edge] at h
  obtain ⟨A₁, A₀, _, _, h, a₁, a₀, b₁, b₀, ha₁, ha₀, hb₁, hb₀, ha, hb⟩ :=
    hχ.exists_edgePullback_cospan e g hg
  have h₁ : AreEquivalentFunctors g (ambientOppositeEdgeFunctor E) :=
    .of_ulift (.of_cospan ⟨a₁, a₀, ha₁, ha₀, ha.symm⟩ ⟨b₁, b₀, hb₁, hb₀, hb.symm⟩)
  exact h₁.trans hE

/-- Let `χ : Sᵒᵖ → Cat∞` classify a Cartesian fibration `p`. Then `χ` factors through `Pr^R` if and
only if the fibers of `p` are presentable and the pullback functors are accessible and preserve
small limits. -/
theorem ClassifiesCartesianFibration.factorsThrough_prRAt_iff {X S : SSet.{max u v}} {p : X ⟶ S}
    {χ : ((SSet.uliftFunctor.{max u v + 1, max u v}).obj S).op ⟶ catInfinity.{max u v}}
    (hχ : ClassifiesCartesianFibration p (cartesianClassifier χ)) :
    FactorsThroughSubcategory χ prRAt.{u, v} ↔
      (∀ s : S _⦋0⦌, IsPresentableQuasicategory.{u, max u v} (strictFiber p s)) ∧
        ∀ (e : (Δ[1] : SSet.{max u v}) ⟶ S) g,
          (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g →
            IsAccessibleFunctor.{u, max u v} g ∧ PreservesSmallLimits.{u, max u v} g := by
  have hp : InnerFibration p := hχ.1.innerFibration
  have (t : (Δ[0] : SSet.{max u v}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  have key (e : (Δ[1] : SSet.{max u v}) ⟶ S)
      (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0))
      (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
      SSet.yonedaEquiv (oppositeClassifierEdge χ e) ∈ prRAt.{u, v}.obj (op ⦋1⦌) ↔
        IsPresentableQuasicategory.{u, max u v} (pullback p (edgeEndpointPoint e 1)) ∧
        IsPresentableQuasicategory.{u, max u v} (pullback p (edgeEndpointPoint e 0)) ∧
        IsAccessibleFunctor.{u, max u v} g ∧ PreservesSmallLimits.{u, max u v} g := by
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{max u v}) (F : C.1 ⟶ D.1),
      oppositeClassifierEdge χ e = catInfinityEdgeOf F :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have h := hχ.areEquivalentFunctors e hg hF
    have := C.2
    have := D.2
    obtain ⟨a, b, ha, hb, hab⟩ := id h
    rw [hF, mem_prRAt_edgeEquiv_symm_iff.{u, v} F, ← h.preservesSmallLimits_iff.{u},
      ← isPresentableQuasicategory_iff_of_categoricalEquivalences ha,
      ← isPresentableQuasicategory_iff_of_categoricalEquivalences hb]
    exact and_congr_right fun h₁ ↦ and_congr_right fun h₂ ↦ and_congr_left' <|
      (h.isAccessibleFunctor_iff h₁ h₂).symm
  have exists_g (e : (Δ[1] : SSet.{max u v}) ⟶ S) :
      ∃ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g :=
    (IntervalCorrespondence.ofEdge p e).exists_isAssociatedRight
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1)
  rw [factorsThrough_prRAt_iff_edge]
  constructor
  · refine fun h ↦ ⟨fun s ↦ ?_, fun e g hg ↦ ((key e g hg).1 (h _)).2.2⟩
    obtain ⟨g, hg⟩ := exists_g (SSet.const s)
    have h₀ := ((key _ g hg).1 (h _)).2.1
    rwa [edgeEndpointPoint_zero, SSet.comp_const] at h₀
  · intro h e'
    obtain ⟨e, rfl⟩ : ∃ e : (Δ[1] : SSet.{max u v}) ⟶ S,
        oppositeEdge ((uliftStdIso.{max u v, max u v + 1} ⦋1⦌).inv ≫
          (SSet.uliftFunctor.{max u v + 1, max u v}).map e) = e' := by
      obtain ⟨e, he⟩ := exists_liftEdge (oppositeEdge e' ≫ opFunctorCompOpFunctorIso.hom.app _)
      refine ⟨e, ?_⟩
      rw [he, oppositeEdge, Functor.map_comp, ← Category.assoc]
      change oppositeEdge (oppositeEdge e') ≫ opFunctorCompOpFunctorIso.hom.app _ = e'
      rw [oppositeEdge_oppositeEdge, Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id _
    obtain ⟨g, hg⟩ := exists_g e
    exact (key e g hg).2 ⟨h.1 _, h.1 _, h.2 e g hg⟩

/-- HTT Proposition 5.5.3.3 (1) under the hypothesis `adjointFunctorTheorem`, which is HTT Corollary
5.5.2.9 (2): a functor between presentable ∞-categories has a left adjoint if and only if it is
accessible and preserves small limits. -/
theorem ClassifiesCartesianFibration.isPresentableFibration_iff_of_adjointFunctorTheorem
    {X S : SSet.{u + 1}} {p : X ⟶ S}
    {χ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj S).op ⟶ largeCatInfinity.{u}}
    (hχ : ClassifiesCartesianFibration p (cartesianClassifier χ))
    (adjointFunctorTheorem : ∀ (D C : SSet.{u + 1}) (G : D ⟶ C),
      IsPresentableQuasicategory.{u, u + 1} D → IsPresentableQuasicategory.{u, u + 1} C →
        ((∃ F : C ⟶ D, IsQuasicategoryLeftAdjoint F G) ↔
          IsAccessibleFunctor.{u, u + 1} G ∧ PreservesSmallLimits.{u, u + 1} G)) :
    IsPresentableFibration.{u, u + 1} p ↔ FactorsThroughSubcategory χ prR.{u} :=
  ((isPresentableFibration_iff_of_cartesian_associatedRight_hasLeftAdjoint hχ.1).trans
    (and_congr_right fun h ↦ forall₃_congr fun _ g _ ↦
      adjointFunctorTheorem _ _ g (h _) (h _))).trans hχ.factorsThrough_prRAt_iff.{u, u + 1}.symm

end

end HigherToposTheory
