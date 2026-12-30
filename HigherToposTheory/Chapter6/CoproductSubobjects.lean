module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter6.UniversalColimits

/-!
# Subobjects of coproducts and coproducts of effective epimorphisms

[HTT §6.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=606) (April 9, 2017,
PDF pp. 606–607, printed pp. 588–589): Remark 6.2.3.9 and Corollary 6.2.3.11.

A small coproduct `∐ X_a` indexed by a set `A : Type u` is a coproduct diagram
`d : N(A) ⋆ Δ⁰ ⟶ C` (`IsCoproductDiagram`, HTT §4.4.1, with `N(A) = nerve (Discrete A)`). Its
summand at `a` is the image of the vertex `discreteNerveVertex A a`, and the inclusion of that
summand is the leg `joinConeLeg d _` of the cone (Book #1079). Most results below hold for a
colimit diagram of any shape `K` along which colimits are universal; the coproduct forms take
`K = N(A)`.

- **Remark 6.2.3.9, decomposition of a monomorphism**:
  `exists_isCartesianTransformation_of_isMonomorphism`. A monomorphism `u` into the cone point
  of a colimit diagram `d` is the component at the cone point of a Cartesian transformation with
  target `d`. Its source is again a colimit diagram, so `u` is the colimit (for `K = N(A)`, the
  coproduct) of its components `u_k`. Since the transformation is Cartesian, each `u_k` is the base
  change of `u` along the leg at `k`, and it is a monomorphism. By HTT Corollary 5.1.2.3
  (`isColimitDiagram_functorSimplicialSet_iff`) a diagram in `Fun(Δ¹, C)` whose two evaluations
  are colimit diagrams is itself one, so this exhibits `u` as a coproduct in `Fun(Δ¹, C)`; that
  comparison is not restated here.
- **Remark 6.2.3.9, the map `θ`**: `InfinitySubobject.pullbackSummands`, which sends a subobject
  of `∐ X_a` to the family of its pullbacks to the summands (for any shape,
  `InfinitySubobject.pullbackLegs`). It reflects the order
  (`InfinitySubobject.pullbackSummands_le_pullbackSummands_iff`), so it is an order embedding
  (`InfinitySubobject.pullbackSummandsEmbedding`) and injective
  (`InfinitySubobject.injective_pullbackSummands`). The order is reflected by
  `InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le` (Book #1079).
- **Remark 6.2.3.9, disjoint coproducts**: when coproducts in `C` are disjoint
  (`DisjointCoproductPullback.HasDisjointCoproducts C`, HTT §6.1.1) and `C` admits an initial
  object, pushouts, all `A`-indexed coproducts, and universal empty and `A`-indexed coproducts,
  the map `θ` is surjective (`InfinitySubobject.surjective_pullbackSummands`), hence bijective
  (`InfinitySubobject.bijective_pullbackSummands`) and an order isomorphism
  (`InfinitySubobject.pullbackSummandsOrderIso`). Following the reuse route noted by Yonoha
  (<https://github.com/higher-category-formalization/higher-topos-theory/pull/1095#issuecomment-8021874879>),
  given subobjects `S_a` of `X_a`, a coproduct cone `q` of chosen representative monomorphisms in
  `Fun(Δ¹, C)` is constructed by HTT Proposition 5.1.2.2
  (`exists_colimitDiagram_functorSimplicialSet`, `isColimitDiagram_functorSimplicialSet_iff`);
  HTT Lemma 6.4.4.4 (`TruncatedCoproductMorphisms.isTruncatedMorphism_coproduct` at degree `-1`)
  makes its apex arrow a monomorphism `M'`, and `TruncatedCoproductMorphisms.isCartesian_summand`
  together with `InfinitySubobject.pullback_mk_eq_mk_of_isCartesianEdge` identifies its pullback
  along each summand inclusion of the target cone `d' := q ≫ arrowEndpoint C 1` with `S_a`.
  Comparing the given coproduct cone `d` with `d'` via
  `IsCoproductDiagram.exists_edge_comp_joinConeLeg` yields a morphism `e` into the apex of `d'`
  so that `e^* [M']` maps under `θ` to `S`. The comparison
  `yonedaEquiv_symm_joinConeLeg_discreteNerveVertex_edge` identifies each leg `joinConeLeg d _`
  with `DisjointCoproductPullback.summand d _`.
- **Corollary 6.2.3.11, as printed**: `exists_coproductMap_isEffectiveEpimorphism`. For coproduct
  diagrams of `X_a` and of `Y_a` and effective epimorphisms `f_a : X_a → Y_a`, there is a map
  `∐ X_a → ∐ Y_a` restricting to `f_a` on every summand in the homotopy category, and it is an
  effective epimorphism. The map comes from the universal property of the coproduct in the
  homotopy category (`IsCoproductDiagram.exists_edge_comp_joinConeLeg`), and coproduct diagrams
  with prescribed summands exist when all `A`-indexed colimits do (`exists_isCoproductDiagram`).
- **Corollary 6.2.3.11, stronger form**: `isEffectiveEpimorphism_of_isCoproductDiagram`. Let
  `f_a : X_a → Y_a` be effective epimorphisms and `φ : c → ∐ Y_a` a morphism whose composite with
  some `i_a : X_a → c` is homotopic to `X_a → Y_a → ∐ Y_a` for every `a`. Then `φ` is an effective
  epimorphism. So every choice of the induced map is one, and `c` need not be a coproduct. For any
  shape `K` this is `isEffectiveEpimorphism_of_forall_comp_joinConeLeg_factors`; with identities
  for the `f_k` it becomes Lemma 6.2.3.13 (`isEffectiveEpimorphism_of_forall_joinConeLeg_factors`,
  Book #1079). The forms `isEffectiveEpimorphism_apex_of_isCoproductDiagram` and
  `isEffectiveEpimorphism_apex_of_isColimitDiagram` take a transformation
  `α : K ⋆ Δ⁰ ⟶ Fun(Δ¹, C)` onto a colimit diagram whose components at the vertices of `K` are
  effective epimorphisms, and conclude that its component at the cone point is one.

**Hypotheses in place of "presentable" and "semitopos".** HTT states 6.2.3.9 for a presentable
∞-category with universal colimits and 6.2.3.11 for a semitopos. Here `C` is a quasicategory with
universal `K`-indexed colimits (`HasUniversalColimitsOfShape K C`, which includes pullbacks) and
all `K`-indexed colimits, for the one shape `K` in use. For the disjoint-coproduct bijectivity of
`θ`, `C` additionally admits an initial object (`HasInitialObject C`), pushouts
(`AdmitsPushouts C`), universal empty colimits (`HasUniversalColimitsOfShape (⊥_ SSet.{u}) C`),
and disjoint coproducts (`DisjointCoproductPullback.HasDisjointCoproducts C`). Every presentable
∞-category with universal colimits and disjoint coproducts satisfies all of these. Corollary
6.2.3.11 also assumes the hypotheses of Proposition 6.2.3.10: universal `N(Δ)ᵒᵖ`-indexed colimits
and all `N(Δ)ᵒᵖ`-indexed colimits. Every semitopos satisfies all of these. No Čech nerve and no
effectiveness of groupoids is assumed.

**Route.** Corollary 6.2.3.11 is proved as printed, from 6.2.3.10 and the injectivity of `θ`.
Suppose `φ^* S = φ^* S'`. Pulling back further along `i_a` gives the same subobject of `X_a` as
pulling back along the inclusion `Y_a → ∐ Y_a` and then along `f_a`, because the square commutes
in the homotopy category (`InfinitySubobject.pullback_comp`). Pulling back along the effective
epimorphism `f_a` is injective, so `S` and `S'` have the same pullback to every summand `Y_a`. As
`θ` is injective, `S = S'`. Neither disjointness nor any colimit property of `c` is used.

Twelve private Book declarations from three modules, plus the unexposed body of
`DisjointCoproductPullback.summand` (`Chapter6/DisjointCoproductPullback`), are reached through
`import all`:
`IsMonoPullbackSquare`, `isMonomorphism_pullbackEdge`, `pullbackEdge_edge`, `isMonomorphism_congr`,
`arr`, `arr_square` and `arrowVertexEdge_eq_evaluatedEdge` (`Chapter6/InfinitySubobjects`);
`CechTruncation.δ_zero_comp_joinEdge`, `CechTruncation.δ_one_comp_joinEdge`,
`CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv` and
`CechTruncation.δ_one_comp_simplicialJoinStdIso_inv` (`Chapter6/CechMonomorphism`); and
`arrowEndpoint_of_point` (`Chapter6/UniversalColimits`).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom
  IsInitial)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Monomorphisms into a colimit -/

/-- The square of a transformation `α` on the edge from the vertex `k` to the cone point commutes
in the homotopy category: going along the leg of the source and then the component at the cone
point agrees with going along the component at `k` and then the leg of the target. -/
private theorem joinConeLeg_square {K C : SSet.{u}} [C.Quasicategory]
    (α : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (k : K _⦋0⦌) :
    homMk (joinConeLeg (α ≫ arrowEndpoint C 0) k) ≫
        homMk (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ α))) =
      homMk (arrowVertexEdge ((simplicialJoinInl K Δ[0] ≫ α).app (op ⦋0⦌) k)) ≫
        homMk (joinConeLeg (α ≫ arrowEndpoint C 1) k) := by
  have h := arr_square (joinConeLeg α k)
  simp only [arr, ← arrowVertexEdge_eq_evaluatedEdge] at h
  exact h

/-- **HTT Remark 6.2.3.9, decomposition of a monomorphism, for any shape.** Let `C` have
universal `K`-indexed colimits and all `K`-indexed colimits, and let `d : K ⋆ Δ⁰ ⟶ C` be a colimit
diagram. Every monomorphism `m` into the cone point of `d` is the component at the cone point of a
Cartesian transformation `β` with target `d` whose source is a colimit diagram. Being Cartesian,
`β` exhibits its component at each vertex `k` of `K` as the base change of `m` along the leg of
`d` at `k`; these components are monomorphisms. -/
theorem exists_isCartesianTransformation_of_isMonomorphism {K C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape K C) (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hd : IsColimitDiagram d)
    (m : InfinityMonoOver (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ d))) :
    ∃ β : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsCartesianTransformation β ∧ β ≫ arrowEndpoint C 1 = d ∧
        (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ β))).edge = m.hom.edge ∧
        IsColimitDiagram (β ≫ arrowEndpoint C 0) ∧
        ∀ k : K _⦋0⦌,
          IsMonomorphism (arrowVertexEdge ((simplicialJoinInl K Δ[0] ≫ β).app (op ⦋0⦌) k)) := by
  let vm := (arrowVertexEquiv C).symm (SSet.yonedaEquiv.symm m.hom.edge)
  obtain ⟨β, hβ, hβt, hβa, hβs⟩ := exists_isCartesianTransformation_isColimitDiagram hU hColim
    hd (SSet.const vm) (by
      rw [arrowEndpoint_of_point, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
        edgeEndpointPoint_one, SSet.Edge.δ_zero_yonedaEquiv_symm, Equiv.symm_apply_apply])
  have hF (k : K _⦋0⦌) : IsMonoPullbackSquare (joinConeLegMap k ≫ β) (joinConeLeg d k) m.hom := by
    refine ⟨(isCartesianTransformation_iff_cartesianEdges β).1 hβ _, ?_, ?_⟩
    · rw [Category.assoc, hβt, yonedaEquiv_symm_joinConeLeg_edge]
    · rw [← Category.assoc, CechTruncation.δ_zero_comp_joinEdge, hβa, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply]
  refine ⟨β, hβ, hβt, ?_, hβs, fun k ↦ ?_⟩
  · rw [arrowVertexEdge_edge_eq, hβa, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  · refine (isMonomorphism_congr ?_).1 (isMonomorphism_pullbackEdge (hF k) m.isMonomorphism)
    rw [pullbackEdge_edge, arrowVertexEdge_edge_eq, ← Category.assoc,
      CechTruncation.δ_one_comp_joinEdge, Category.assoc, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]

/-! ### The map `θ` on subobjects -/

namespace InfinitySubobject

variable {K C : SSet.{u}} [C.Quasicategory]

/-- **The map `θ` of HTT Remark 6.2.3.9, for any shape.** For a diagram `d : K ⋆ Δ⁰ ⟶ C` in an
∞-category with pullbacks, the monotone map from `Sub` of the cone point to the product of the
posets `Sub(d(k))` over the vertices `k` of `K`. It pulls a subobject back along each leg of `d`. -/
@[expose]
protected def pullbackLegs (hp : IsCartesianFibration (arrowEndpoint C 1))
    (d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ d)) →o
      ((k : K _⦋0⦌) → InfinitySubobject ((simplicialJoinInl K Δ[0] ≫ d).app (op ⦋0⦌) k)) :=
  OrderHom.pi fun k ↦ InfinitySubobject.pullback hp (joinConeLeg d k)

@[simp]
theorem pullbackLegs_apply (hp : IsCartesianFibration (arrowEndpoint C 1))
    (d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (S : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ d))) (k : K _⦋0⦌) :
    InfinitySubobject.pullbackLegs hp d S k = InfinitySubobject.pullback hp (joinConeLeg d k) S :=
  rfl

/-- **HTT Remark 6.2.3.9: `θ` reflects the order, for any shape.** If `C` has universal
`K`-indexed colimits and all `K`-indexed colimits and `d` is a colimit diagram, then
`θ S ≤ θ S'` exactly when `S ≤ S'`. -/
theorem pullbackLegs_le_pullbackLegs_iff (hU : HasUniversalColimitsOfShape K C)
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hd : IsColimitDiagram d)
    {S S' : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ d))} :
    InfinitySubobject.pullbackLegs hU.1 d S ≤ InfinitySubobject.pullbackLegs hU.1 d S' ↔
      S ≤ S' := by
  refine ⟨fun h ↦ ?_, fun h ↦ (InfinitySubobject.pullbackLegs hU.1 d).monotone h⟩
  obtain ⟨m, rfl⟩ := mk_surjective S
  obtain ⟨m', rfl⟩ := mk_surjective S'
  refine mk_le_mk.2 (InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le hU hColim hd
    fun k ↦ ?_)
  have hk := h k
  rw [pullbackLegs_apply, pullbackLegs_apply, pullback_mk, pullback_mk, mk_le_mk] at hk
  exact hk

/-- **HTT Remark 6.2.3.9: `θ` is an order embedding, for any shape.** -/
@[expose]
def pullbackLegsEmbedding (hU : HasUniversalColimitsOfShape K C)
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hd : IsColimitDiagram d) :
    InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ d)) ↪o
      ((k : K _⦋0⦌) → InfinitySubobject ((simplicialJoinInl K Δ[0] ≫ d).app (op ⦋0⦌) k)) :=
  OrderEmbedding.ofMapLEIff (InfinitySubobject.pullbackLegs hU.1 d)
    fun _ _ ↦ pullbackLegs_le_pullbackLegs_iff hU hColim hd

@[simp]
theorem pullbackLegsEmbedding_apply (hU : HasUniversalColimitsOfShape K C)
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hd : IsColimitDiagram d)
    (S : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ d))) :
    pullbackLegsEmbedding hU hColim hd S = InfinitySubobject.pullbackLegs hU.1 d S :=
  rfl

/-- **HTT Remark 6.2.3.9: `θ` is injective, for any shape.** -/
theorem injective_pullbackLegs (hU : HasUniversalColimitsOfShape K C)
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hd : IsColimitDiagram d) :
    Function.Injective (InfinitySubobject.pullbackLegs hU.1 d) :=
  (pullbackLegsEmbedding hU hColim hd).injective

end InfinitySubobject

/-! ### Colimits of effective epimorphisms -/

/-- If `φ ∘ i ≃ ι ∘ f` in the homotopy category, then two subobjects with the same pullback along
`φ` have the same pullback along `ι` and then `f`. -/
private theorem pullback_pullback_eq_of_comm {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {x y c z : C _⦋0⦌} {φ : SSet.Edge c z}
    {f : SSet.Edge x y} {ι : SSet.Edge y z}
    {i : HomotopyCategory.mk x ⟶ HomotopyCategory.mk c} (hi : i ≫ homMk φ = homMk f ≫ homMk ι)
    {S S' : InfinitySubobject z}
    (h : InfinitySubobject.pullback hp φ S = InfinitySubobject.pullback hp φ S') :
    InfinitySubobject.pullback hp f (InfinitySubobject.pullback hp ι S) =
      InfinitySubobject.pullback hp f (InfinitySubobject.pullback hp ι S') := by
  obtain ⟨g, rfl⟩ : ∃ g : SSet.Edge x c, homMk g = i := exists_edge_of_homotopyCategory_hom i
  have hgφ : homMk g ≫ homMk φ = homMk (g.comp φ) :=
    SSet.HomotopyCategory.homMk_comp_homMk (SSet.Edge.compStruct g φ)
  have e₁ := InfinitySubobject.pullback_comp hp hgφ
  have e₂ := InfinitySubobject.pullback_comp hp (hi.symm.trans hgφ)
  have key : InfinitySubobject.pullback hp (g.comp φ) S =
      InfinitySubobject.pullback hp (g.comp φ) S' :=
    (DFunLike.congr_fun e₁ S).trans
      ((congrArg (InfinitySubobject.pullback hp g) h).trans (DFunLike.congr_fun e₁ S').symm)
  exact (DFunLike.congr_fun e₂ S).symm.trans (key.trans (DFunLike.congr_fun e₂ S'))

/-- **HTT Corollary 6.2.3.11, for any shape, in the homotopy category.** Let `C` satisfy the
hypotheses of HTT Proposition 6.2.3.10 (universal `N(Δ)ᵒᵖ`-indexed colimits and all such
colimits), and also have universal `K`-indexed colimits and all `K`-indexed colimits. Let
`q : K ⋆ Δ⁰ ⟶ C` be a colimit diagram with cone point `Y`, and `φ : c → Y` a morphism. Suppose that
for every vertex `k` of `K` there are an effective epimorphism `f_k : x_k → q(k)` and a map
`i_k : x_k → c` with `φ ∘ i_k ≃ ι_k ∘ f_k`, where `ι_k` is the leg of `q` at `k`. Then `φ` is an
effective epimorphism.

By Proposition 6.2.3.10 it suffices that `φ^*` is injective on subobjects of `Y`. If
`φ^* S = φ^* S'`, pulling back further along `i_k` gives `f_k^* (ι_k^* S) = f_k^* (ι_k^* S')`.
Pulling back along the effective epimorphism `f_k` is injective, so `ι_k^* S = ι_k^* S'` for every
`k`, and `S = S'` because `θ` is injective. With identities for the `f_k` this is HTT Lemma
6.2.3.13 (`isEffectiveEpimorphism_of_forall_joinConeLeg_factors`). -/
theorem isEffectiveEpimorphism_of_forall_comp_joinConeLeg_factors {K C : SSet.{u}}
    [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUK : HasUniversalColimitsOfShape K C) (hColimK : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hq : IsColimitDiagram q) {c : C _⦋0⦌}
    (φ : SSet.Edge c (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ q)))
    (x : K _⦋0⦌ → C _⦋0⦌) (f : ∀ k, SSet.Edge (x k) ((simplicialJoinInl K Δ[0] ≫ q).app _ k))
    (hf : ∀ k, IsEffectiveEpimorphism (f k))
    (i : ∀ k, HomotopyCategory.mk (x k) ⟶ HomotopyCategory.mk c)
    (hi : ∀ k, i k ≫ homMk φ = homMk (f k) ≫ homMk (joinConeLeg q k)) :
    IsEffectiveEpimorphism φ := by
  refine isEffectiveEpimorphism_of_injective_pullback hU hColim fun S S' h ↦ ?_
  refine InfinitySubobject.injective_pullbackLegs hUK hColimK hq (funext fun k ↦ ?_)
  exact InfinitySubobject.injective_pullback hU hColim (hf k)
    (pullback_pullback_eq_of_comm hU.1 (hi k) h)

/-- **HTT Corollary 6.2.3.11, for any shape, for a transformation of diagrams.** In the setting
of `isEffectiveEpimorphism_of_forall_comp_joinConeLeg_factors`, let `α : K ⋆ Δ⁰ ⟶ Fun(Δ¹, C)` be
a transformation whose target is a colimit diagram and whose component at every vertex of `K` is
an effective epimorphism. Then its component at the cone point is an effective epimorphism. The
source of `α` may be any cone: the square of `α` on the edge from `k` to the cone point supplies
the factorization. -/
theorem isEffectiveEpimorphism_apex_of_isColimitDiagram {K C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUK : HasUniversalColimitsOfShape K C) (hColimK : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (α : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₁ : IsColimitDiagram (α ≫ arrowEndpoint C 1))
    (hK : ∀ k : K _⦋0⦌, IsEffectiveEpimorphism
      (arrowVertexEdge ((simplicialJoinInl K Δ[0] ≫ α).app (op ⦋0⦌) k))) :
    IsEffectiveEpimorphism
      (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ α))) :=
  isEffectiveEpimorphism_of_forall_comp_joinConeLeg_factors hU hColim hUK hColimK h₁ _ _
    (fun k ↦ arrowVertexEdge ((simplicialJoinInl K Δ[0] ≫ α).app (op ⦋0⦌) k)) hK
    (fun k ↦ homMk (joinConeLeg (α ≫ arrowEndpoint C 0) k)) (joinConeLeg_square α)

/-! ### Coproducts -/

/-- Every vertex of `N(Discrete A)` is the vertex at some `a : A`. -/
private theorem exists_yonedaEquiv_discreteNerveVertex {A : Type u}
    (k : (nerve (Discrete A)) _⦋0⦌) :
    ∃ a : A, SSet.yonedaEquiv (discreteNerveVertex A a) = k := by
  let k' : ComposableArrows (Discrete A) 0 := k
  refine ⟨(k'.obj 0).as, (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans ?_⟩
  exact CategoryTheory.Functor.ext (fun i ↦ by fin_cases i; rfl)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

namespace InfinitySubobject

variable {C : SSet.{u}} [C.Quasicategory] {A : Type u}

/-- **The map `θ : Sub(∐ X_a) → ∏ Sub(X_a)` of HTT Remark 6.2.3.9.** For a diagram
`d : N(A) ⋆ Δ⁰ ⟶ C` on a set `A`, with summands `X_a = d(a)` and, when `d` is a coproduct
diagram, cone point `∐ X_a`: pull a subobject back along each inclusion `X_a → ∐ X_a`. -/
@[expose]
protected def pullbackSummands (hp : IsCartesianFibration (arrowEndpoint C 1))
    (d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C) :
    InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d)) →o
      ((a : A) → InfinitySubobject ((simplicialJoinInl _ Δ[0] ≫ d).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex A a)))) :=
  OrderHom.pi fun a ↦
    InfinitySubobject.pullback hp (joinConeLeg d (SSet.yonedaEquiv (discreteNerveVertex A a)))

@[simp]
theorem pullbackSummands_apply (hp : IsCartesianFibration (arrowEndpoint C 1))
    (d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C)
    (S : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d))) (a : A) :
    InfinitySubobject.pullbackSummands hp d S a =
      InfinitySubobject.pullback hp
        (joinConeLeg d (SSet.yonedaEquiv (discreteNerveVertex A a))) S :=
  rfl

/-- **HTT Remark 6.2.3.9: `θ` reflects the order.** Let `C` have universal `A`-indexed
coproducts and all `A`-indexed coproducts, and let `d` be a coproduct diagram. Then `θ S ≤ θ S'`
exactly when `S ≤ S'`. -/
theorem pullbackSummands_le_pullbackSummands_iff
    (hU : HasUniversalColimitsOfShape (nerve (Discrete A)) C)
    (hColim : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c)
    {d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C} (hd : IsCoproductDiagram d)
    {S S' : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d))} :
    InfinitySubobject.pullbackSummands hU.1 d S ≤ InfinitySubobject.pullbackSummands hU.1 d S' ↔
      S ≤ S' := by
  rw [← pullbackLegs_le_pullbackLegs_iff hU hColim hd]
  refine ⟨fun h k ↦ ?_, fun h a ↦ h _⟩
  obtain ⟨a, rfl⟩ := exists_yonedaEquiv_discreteNerveVertex k
  exact h a

/-- **HTT Remark 6.2.3.9: `θ : Sub(∐ X_a) → ∏ Sub(X_a)` is an order embedding**, when `C` has
universal `A`-indexed coproducts and all `A`-indexed coproducts. -/
@[expose]
def pullbackSummandsEmbedding (hU : HasUniversalColimitsOfShape (nerve (Discrete A)) C)
    (hColim : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c)
    {d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C} (hd : IsCoproductDiagram d) :
    InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d)) ↪o
      ((a : A) → InfinitySubobject ((simplicialJoinInl _ Δ[0] ≫ d).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex A a)))) :=
  OrderEmbedding.ofMapLEIff (InfinitySubobject.pullbackSummands hU.1 d)
    fun _ _ ↦ pullbackSummands_le_pullbackSummands_iff hU hColim hd

@[simp]
theorem pullbackSummandsEmbedding_apply (hU : HasUniversalColimitsOfShape (nerve (Discrete A)) C)
    (hColim : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c)
    {d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C} (hd : IsCoproductDiagram d)
    (S : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d))) :
    pullbackSummandsEmbedding hU hColim hd S = InfinitySubobject.pullbackSummands hU.1 d S :=
  rfl

/-- **HTT Remark 6.2.3.9: `θ` is injective.** -/
theorem injective_pullbackSummands (hU : HasUniversalColimitsOfShape (nerve (Discrete A)) C)
    (hColim : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c)
    {d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C} (hd : IsCoproductDiagram d) :
    Function.Injective (InfinitySubobject.pullbackSummands hU.1 d) :=
  (pullbackSummandsEmbedding hU hColim hd).injective

end InfinitySubobject

/-- **HTT Corollary 6.2.3.11.** Let `C` satisfy the hypotheses of HTT Proposition 6.2.3.10 and
have universal `A`-indexed coproducts and all `A`-indexed coproducts. Let `q` be a coproduct
diagram on a set `A`, with summands `Y_a` and cone point `∐ Y_a`, and let `f_a : X_a → Y_a` be
effective epimorphisms. A morphism `φ : c → ∐ Y_a` together with maps `i_a : X_a → c` such that
`φ ∘ i_a ≃ ι_a ∘ f_a` for every `a` is an effective epimorphism. For `c = ∐ X_a` with its
inclusions `i_a`, this says that the induced map `∐ f_a` is an effective epimorphism, for any
choice of that map up to homotopy; `c` need not be a coproduct. -/
theorem isEffectiveEpimorphism_of_isCoproductDiagram {A : Type u} {C : SSet.{u}}
    [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUA : HasUniversalColimitsOfShape (nerve (Discrete A)) C)
    (hColimA : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c)
    {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C} (hq : IsCoproductDiagram q)
    {c : C _⦋0⦌} (φ : SSet.Edge c (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ q)))
    (X : A → C _⦋0⦌)
    (f : ∀ a, SSet.Edge (X a)
      ((simplicialJoinInl _ Δ[0] ≫ q).app _ (SSet.yonedaEquiv (discreteNerveVertex A a))))
    (hf : ∀ a, IsEffectiveEpimorphism (f a))
    (i : ∀ a, HomotopyCategory.mk (X a) ⟶ HomotopyCategory.mk c)
    (hi : ∀ a, i a ≫ homMk φ =
      homMk (f a) ≫ homMk (joinConeLeg q (SSet.yonedaEquiv (discreteNerveVertex A a)))) :
    IsEffectiveEpimorphism φ := by
  refine isEffectiveEpimorphism_of_injective_pullback hU hColim fun S S' h ↦ ?_
  refine InfinitySubobject.injective_pullbackSummands hUA hColimA hq (funext fun a ↦ ?_)
  exact InfinitySubobject.injective_pullback hU hColim (hf a)
    (pullback_pullback_eq_of_comm hU.1 (hi a) h)

/-- **HTT Corollary 6.2.3.11.** Let `C` satisfy the hypotheses of HTT Proposition 6.2.3.10 and
have universal `A`-indexed coproducts and all `A`-indexed coproducts. Let
`α : N(A) ⋆ Δ⁰ ⟶ Fun(Δ¹, C)` be a transformation of diagrams on a set `A` whose target is a
coproduct diagram, with cone point `∐ Y_a`, and whose component `f_a : X_a → Y_a` at every `a` is
an effective epimorphism. Then the component at the cone point is an effective epimorphism. When
the source of `α` is a coproduct diagram too, that component is the induced map
`∐ f_a : ∐ X_a → ∐ Y_a`, as printed; the source may be any cone. -/
theorem isEffectiveEpimorphism_apex_of_isCoproductDiagram {A : Type u} {C : SSet.{u}}
    [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUA : HasUniversalColimitsOfShape (nerve (Discrete A)) C)
    (hColimA : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c)
    (α : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h₁ : IsCoproductDiagram (α ≫ arrowEndpoint C 1))
    (hA : ∀ a : A, IsEffectiveEpimorphism (arrowVertexEdge
      ((simplicialJoinInl _ Δ[0] ≫ α).app (op ⦋0⦌) (SSet.yonedaEquiv (discreteNerveVertex A a))))) :
    IsEffectiveEpimorphism
      (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr (nerve (Discrete A)) Δ[0] ≫ α))) :=
  isEffectiveEpimorphism_apex_of_isColimitDiagram hU hColim hUA hColimA α h₁ fun k ↦ by
    obtain ⟨a, rfl⟩ := exists_yonedaEquiv_discreteNerveVertex k
    exact hA a

/-! ### The induced map of a coproduct -/

/-- The face `δ i` of `Δ²` followed by the inverse of `Δ⁰ ⋆ Δ¹ ≅ Δ²` is `Δ⁰ ⋆ δ i`. -/
private theorem δ_succ_comp_simplicialJoinStdIso_zero_one_inv (i : Fin 2) :
    stdSimplex.δ i.succ ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) := by
  have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  have hδ : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i)) =
      (stdSimplex.δ i.succ : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
    rw [CosimplicialObject.δ]; congr 1; ext j : 3; fin_cases i <;> fin_cases j <;> rfl
  rw [CategoryTheory.Functor.map_id, hδ] at h
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- The face `δ 0` of `Δ²` followed by the inverse of `Δ⁰ ⋆ Δ¹ ≅ Δ²` is the inclusion of `Δ¹`. -/
private theorem δ_zero_comp_simplicialJoinStdIso_zero_one_inv :
    stdSimplex.δ 0 ≫ (simplicialJoinStdIso.{u} 0 1).inv = simplicialJoinInr _ _ := by
  have hδ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) =
      (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
    rw [CosimplicialObject.δ]; congr 1; ext j : 3; fin_cases j <;> rfl
  rw [← hδ, ← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem simplicialJoin_map_comm {X X' Y Y' : SSet.{u}} (g : X ⟶ X') (f : Y ⟶ Y') :
    simplicialJoinBifunctor.map (𝟙 X ×ₘ f) ≫ simplicialJoinBifunctor.map (g ×ₘ 𝟙 Y') =
      simplicialJoinBifunctor.map (g ×ₘ 𝟙 Y) ≫ simplicialJoinBifunctor.map (𝟙 X' ×ₘ f) := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1

private theorem simplicialJoin_map_comp_left {X X' X'' Y : SSet.{u}} (g : X ⟶ X')
    (g' : X' ⟶ X'') :
    simplicialJoinBifunctor.map (g ×ₘ 𝟙 Y) ≫ simplicialJoinBifunctor.map (g' ×ₘ 𝟙 Y) =
      simplicialJoinBifunctor.map ((g ≫ g') ×ₘ 𝟙 Y) := by
  rw [← CategoryTheory.Functor.map_comp]
  congr 1

/-- An edge `x → z`, read as a map `Δ⁰ ⋆ Δ⁰ ⟶ C`. -/
private abbrev edgeJoinMap {C : SSet.{u}} {x z : C _⦋0⦌} (g : SSet.Edge x z) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C :=
  (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm g.edge

private theorem inl_edgeJoinMap {C : SSet.{u}} {x z : C _⦋0⦌} (g : SSet.Edge x z) :
    simplicialJoinInl _ _ ≫ edgeJoinMap g = SSet.yonedaEquiv.symm x := by
  rw [← CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, g.src_eq]

private theorem inr_edgeJoinMap {C : SSet.{u}} {x z : C _⦋0⦌} (g : SSet.Edge x z) :
    simplicialJoinInr _ _ ≫ edgeJoinMap g = SSet.yonedaEquiv.symm z := by
  rw [← CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, g.tgt_eq]

/-- **Maps out of a coproduct, in the homotopy category.** Let `d` be a coproduct diagram on a
set `A` with summands `X_a`, and let `g_a : X_a → z` be morphisms. Then some `φ : ∐ X_a → z`
restricts to `g_a` along every inclusion, in the homotopy category.

The morphisms `g_a` form a vertex of the undercategory of the diagram on `A`
(`simplicialUndercategoryCoproductHomEquiv`), and an edge to it from the initial vertex `d`
restricts, on each summand, to a 2-simplex with faces `ι_a`, `φ` and `g_a`. -/
theorem IsCoproductDiagram.exists_edge_comp_joinConeLeg {A : Type u} {C : SSet.{u}}
    [C.Quasicategory] {d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C}
    (hd : IsCoproductDiagram d) {z : C _⦋0⦌}
    (g : ∀ a, SSet.Edge ((simplicialJoinInl _ Δ[0] ≫ d).app _
      (SSet.yonedaEquiv (discreteNerveVertex A a))) z) :
    ∃ φ : SSet.Edge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d)) z,
      ∀ a, homMk (joinConeLeg d (SSet.yonedaEquiv (discreteNerveVertex A a))) ≫ homMk φ =
        homMk (g a) := by
  let p : nerve (Discrete A) ⟶ C := simplicialJoinInl _ Δ[0] ≫ d
  let q : A → ((Δ[0] : SSet.{u}) ⟶ C) := fun a ↦ discreteNerveVertex A a ≫ p
  have hq (a : A) : SSet.yonedaEquiv.symm (p.app _ (SSet.yonedaEquiv (discreteNerveVertex A a))) =
      q a := by
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
  -- The vertex of `C_{q a /}` given by `g a`.
  let h : ∀ a, (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (q a) := fun a ↦
    (simplicialUndercategoryHomEquiv (q a) Δ[0]).symm ⟨edgeJoinMap (g a), by
      rw [inl_edgeJoinMap, hq]⟩
  have hhval (a : A) :
      (simplicialUndercategoryHomEquiv (q a) Δ[0] (h a)).val = edgeJoinMap (g a) := by
    simp only [h, Equiv.apply_symm_apply]
  have hcompat (a : A) : h a ≫ simplicialUndercategoryProjection (q a) =
      SSet.yonedaEquiv.symm z := by
    rw [simplicialUndercategoryProjection_homEquiv, hhval, inr_edgeJoinMap]
  -- Together they form a vertex of the undercategory of the diagram on `A`.
  let s : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (Sigma.desc q) :=
    (simplicialUndercategoryCoproductHomEquiv q Δ[0]).symm
      ⟨(SSet.yonedaEquiv.symm z, h), hcompat⟩
  have hs : (simplicialUndercategoryCoproductHomEquiv q Δ[0] s).val =
      (SSet.yonedaEquiv.symm z, h) := by
    simp only [s, Equiv.apply_symm_apply]
  have hpq : (discreteNerveIsoCoproduct A).hom ≫ Sigma.desc q ≫ 𝟙 C = p := by
    rw [Category.comp_id, ← Iso.eq_inv_comp]
    apply Sigma.hom_ext
    intro a
    rw [Sigma.ι_comp_desc, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι]
  let t' : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p :=
    s ≫ simplicialUndercategoryChange (Sigma.desc q) (discreteNerveIsoCoproduct A).hom (𝟙 C) hpq
  -- An edge from the initial vertex `d` to it.
  let cd := (simplicialUndercategoryVertexEquiv p).symm ⟨d, rfl⟩
  have hcd : IsInitial (simplicialUndercategory p) cd := hd
  obtain ⟨e, he₁, he₀⟩ := hcd.exists_hom (SSet.yonedaEquiv t')
  let m := (simplicialUndercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e)).val
  have hmδ (i : Fin 2) : simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ i) ≫ m =
      (simplicialUndercategoryHomEquiv p Δ[0]
        (SSet.yonedaEquiv.symm ((simplicialUndercategory p).δ i e))).val := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, simplicialUndercategoryHomEquiv_naturality]
  have hm₁ : simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 1) ≫ m = d := by
    rw [hmδ, he₁, ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  have hm₀ : simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 0) ≫ m =
      simplicialJoinBifunctor.map ((discreteNerveIsoCoproduct A).hom ×ₘ 𝟙 _) ≫
        (simplicialUndercategoryHomEquiv (Sigma.desc q) Δ[0] s).val := by
    rw [hmδ, he₀, Equiv.symm_apply_apply, simplicialUndercategoryHomEquiv_change,
      Category.comp_id]
  -- The cone-point component of that edge is `φ`.
  let φ : SSet.Edge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d)) z :=
    SSet.Edge.mk (SSet.yonedaEquiv (simplicialJoinInr _ Δ[1] ≫ m)) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        ← simplicialJoinInr_naturality (𝟙 (nerve (Discrete A))) (stdSimplex.δ 1),
        Category.assoc, hm₁]) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        ← simplicialJoinInr_naturality (𝟙 (nerve (Discrete A))) (stdSimplex.δ 0),
        Category.assoc, hm₀, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        ← simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryCoproductHomEquiv_apply_fst, hs, Equiv.apply_symm_apply])
  refine ⟨φ, fun a ↦ ?_⟩
  -- On the summand at `a`, the edge restricts to a 2-simplex with faces `ι_a`, `φ`, `g a`.
  let v := discreteNerveVertex A a
  let σ : (Δ[2] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 0 1).inv ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 Δ[1]) ≫ m
  have h₀ : C.δ 0 (SSet.yonedaEquiv σ) = φ.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    simp only [σ]
    rw [← Category.assoc, δ_zero_comp_simplicialJoinStdIso_zero_one_inv, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp]
    rfl
  have h₁ : C.δ 1 (SSet.yonedaEquiv σ) = (g a).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    simp only [σ]
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, ← Category.assoc,
      δ_succ_comp_simplicialJoinStdIso_zero_one_inv, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map _), simplicialJoin_map_comm, Category.assoc,
      hm₀, ← Category.assoc (simplicialJoinBifunctor.map _), simplicialJoin_map_comp_left,
      discreteNerveVertex_comp_hom]
    have hc := simplicialUndercategoryHomEquiv_change (Sigma.desc q) (Sigma.ι _ a) (𝟙 C)
      (by rw [Category.comp_id, Sigma.ι_comp_desc]) s
    rw [← simplicialUndercategoryCoproductHomEquiv_apply_snd, hs, Category.comp_id] at hc
    rw [← hc, hhval, edgeJoinMap, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have h₂ : C.δ 2 (SSet.yonedaEquiv σ) =
      (joinConeLeg d (SSet.yonedaEquiv (discreteNerveVertex A a))).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, joinConeLeg_edge]
    simp only [σ]
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, ← Category.assoc,
      δ_succ_comp_simplicialJoinStdIso_zero_one_inv, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map _), simplicialJoin_map_comm, Category.assoc,
      hm₁]
    congr 3
  exact SSet.HomotopyCategory.homMk_comp_homMk
    (SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σ) h₂ h₀ h₁)

/-- **Coproducts with prescribed summands.** If every `A`-indexed diagram in `C` has a colimit,
then every family `X : A → C` has a coproduct diagram restricting to `discreteDiagram X`, whose
summand at `a` is `X a`. -/
theorem exists_isCoproductDiagram {A : Type u} {C : SSet.{u}}
    (hColimA : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c) (X : A → C _⦋0⦌) :
    ∃ d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl _ Δ[0] ≫ d = discreteDiagram X ∧ IsCoproductDiagram d ∧
      ∀ a, (simplicialJoinInl _ Δ[0] ≫ d).app _ (SSet.yonedaEquiv (discreteNerveVertex A a)) =
        X a := by
  obtain ⟨c, hc⟩ := hColimA (discreteDiagram X)
  refine ⟨(simplicialUndercategoryVertexEquiv _ c).val, (simplicialUndercategoryVertexEquiv _ c).2,
    (isInfinityColimit_iff_isColimitDiagram _ c).1 hc, fun a ↦ ?_⟩
  rw [(simplicialUndercategoryVertexEquiv _ c).2, ← SSet.yonedaEquiv_comp,
    discreteNerveVertex_comp_discreteDiagram, Equiv.apply_symm_apply]

/-- **HTT Corollary 6.2.3.11, as printed.** Let `C` satisfy the hypotheses of HTT Proposition
6.2.3.10 and have universal `A`-indexed coproducts and all `A`-indexed coproducts. Let `dX` and
`dY` be coproduct diagrams on a set `A`, with summands `X_a` and `Y_a`, and let
`f_a : X_a → Y_a` be effective epimorphisms. Then there is an induced map `∐ X_a → ∐ Y_a`,
which restricts to `f_a` on every summand in the homotopy category, and it is an effective
epimorphism. By `isEffectiveEpimorphism_of_isCoproductDiagram`, so is every other map with this
property. -/
theorem exists_coproductMap_isEffectiveEpimorphism {A : Type u} {C : SSet.{u}}
    [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUA : HasUniversalColimitsOfShape (nerve (Discrete A)) C)
    (hColimA : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c)
    {dX dY : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C}
    (hdX : IsCoproductDiagram dX) (hdY : IsCoproductDiagram dY)
    (f : ∀ a, SSet.Edge
      ((simplicialJoinInl _ Δ[0] ≫ dX).app _ (SSet.yonedaEquiv (discreteNerveVertex A a)))
      ((simplicialJoinInl _ Δ[0] ≫ dY).app _ (SSet.yonedaEquiv (discreteNerveVertex A a))))
    (hf : ∀ a, IsEffectiveEpimorphism (f a)) :
    ∃ φ : SSet.Edge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ dX))
        (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ dY)),
      (∀ a, homMk (joinConeLeg dX (SSet.yonedaEquiv (discreteNerveVertex A a))) ≫ homMk φ =
        homMk (f a) ≫ homMk (joinConeLeg dY (SSet.yonedaEquiv (discreteNerveVertex A a)))) ∧
      IsEffectiveEpimorphism φ := by
  choose g hg using fun a ↦ exists_edge_of_homotopyCategory_hom
    (homMk (f a) ≫ homMk (joinConeLeg dY (SSet.yonedaEquiv (discreteNerveVertex A a))))
  obtain ⟨φ, hφ⟩ := hdX.exists_edge_comp_joinConeLeg g
  have hφ' (a : A) := (hφ a).trans (hg a)
  exact ⟨φ, hφ', isEffectiveEpimorphism_of_isCoproductDiagram hU hColim hUA hColimA hdY φ _ f hf
    (fun a ↦ homMk (joinConeLeg dX (SSet.yonedaEquiv (discreteNerveVertex A a)))) hφ'⟩

/-! ### Disjoint coproducts and bijectivity of `θ` -/

/-- The leg `joinConeLeg d _` of a coproduct cone at the vertex for `a : A` agrees with
`DisjointCoproductPullback.summand d a`. -/
theorem yonedaEquiv_symm_joinConeLeg_discreteNerveVertex_edge {A : Type u} {C : SSet.{u}}
    (d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C) (a : A) :
    SSet.yonedaEquiv.symm
        (joinConeLeg d (SSet.yonedaEquiv (discreteNerveVertex A a))).edge =
      DisjointCoproductPullback.summand d a := by
  rw [yonedaEquiv_symm_joinConeLeg_edge, joinConeLegMap, DisjointCoproductPullback.summand]
  have h : (SSet.const (SSet.yonedaEquiv (discreteNerveVertex A a)) :
      (Δ[0] : SSet.{u}) ⟶ nerve (Discrete A)) = discreteNerveVertex A a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  rw [h, Category.assoc]

namespace InfinitySubobject

variable {C : SSet.{u}} [C.Quasicategory] {A : Type u}

/-- **HTT Remark 6.2.3.9: `θ : Sub(∐ X_a) → ∏ Sub(X_a)` is surjective when coproducts are
disjoint.** Let `C` have all `A`-indexed coproducts, an initial object, pushouts, universal empty
and `A`-indexed coproducts, and disjoint coproducts. Then for any coproduct diagram `d`, every
family of subobjects of the summands `X_a` is the pullback along the summand inclusions of a
subobject of the cone point `∐ X_a`. -/
theorem surjective_pullbackSummands
    (hColimA : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hInitial : HasInitialObject C) (hPushouts : AdmitsPushouts C)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) C)
    (hUA : HasUniversalColimitsOfShape (nerve (Discrete A)) C)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts C)
    {d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C} (hd : IsCoproductDiagram d) :
    Function.Surjective (InfinitySubobject.pullbackSummands hUA.1 d) := by
  intro S
  choose m hm using fun a ↦ InfinitySubobject.mk_surjective (S a)
  let D : nerve (Discrete A) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    discreteDiagram fun a ↦ (arrowVertexEquiv C).symm (SSet.yonedaEquiv.symm (m a).hom.edge)
  have hColimShape (f : nerve (Discrete A) ⟶ C) :
      ∃ c : simplicialRightCone (nerve (Discrete A)) ⟶ C,
        simplicialRightConeDiagram.app (nerve (Discrete A)) ≫ c = f ∧ IsColimitDiagram c := by
    obtain ⟨c, hc⟩ := hColimA f
    exact ⟨(simplicialUndercategoryVertexEquiv f c).val,
      (simplicialUndercategoryVertexEquiv f c).2,
      (isInfinityColimit_iff_isColimitDiagram f c).1 hc⟩
  obtain ⟨q₀, hq_res, hq_colim⟩ :=
    exists_colimitDiagram_functorSimplicialSet (S := (Δ[1] : SSet.{u})) D fun s ↦
      hColimShape (D ≫ evalAtVertex s C)
  have hq_eval := (isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{u})) q₀ fun s ↦
    hColimShape ((simplicialRightConeDiagram.app _ ≫ q₀) ≫ evalAtVertex s C)).1 hq_colim
  let q : TruncatedCoproductMorphisms.CoproductArrow A C := q₀
  have hq_inl : simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ q = D := hq_res
  have h₀ : IsColimitDiagram (q ≫ arrowEndpoint C 0) :=
    hq_eval (stdSimplex.obj₀Equiv.symm 0)
  have h₁ : IsColimitDiagram (q ≫ arrowEndpoint C 1) :=
    hq_eval (stdSimplex.obj₀Equiv.symm 1)
  have hSummandV (a : A) :
      TruncatedCoproductMorphisms.summandVertex q a =
        (arrowVertexEquiv C).symm (SSet.yonedaEquiv.symm (m a).hom.edge) := by
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ DisjointCoproductPullback.summand q a) = _
    rw [DisjointCoproductPullback.summand_source, hq_inl,
      discreteNerveVertex_comp_discreteDiagram, Equiv.apply_symm_apply]
  have hSummandMono (a : A) :
      IsTruncatedMorphism (-1)
        (arrowVertexEdge (TruncatedCoproductMorphisms.summandVertex q a)) := by
    refine (isMonomorphism_congr ?_).1 (m a).isMonomorphism
    rw [arrowVertexEdge_edge_eq, hSummandV a, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hApexMono :
      IsMonomorphism (arrowVertexEdge (TruncatedCoproductMorphisms.apexVertex q)) :=
    TruncatedCoproductMorphisms.isTruncatedMorphism_coproduct hColimA hInitial hPushouts
      hUnivInitial hUA hDis (by norm_num) q h₀ h₁ hSummandMono
  let d' : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C := q ≫ arrowEndpoint C 1
  have hTgt : (arrowEndpoint C 1).app (op ⦋0⦌) (TruncatedCoproductMorphisms.apexVertex q) =
      SSet.yonedaEquiv (simplicialJoinInr (nerve (Discrete A)) Δ[0] ≫ d') := by
    change (arrowEndpoint C 1).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInr (nerve (Discrete A)) Δ[0] ≫ q)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
  let M' : InfinityMonoOver (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d')) :=
    ⟨(arrowEndpoint C 0).app (op ⦋0⦌) (TruncatedCoproductMorphisms.apexVertex q),
      (arrowVertexEdge (TruncatedCoproductMorphisms.apexVertex q)).ofEq rfl hTgt,
      (isMonomorphism_congr rfl).1 hApexMono⟩
  have hX (a : A) :
      (simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ d').app (op ⦋0⦌)
          (SSet.yonedaEquiv (discreteNerveVertex A a)) =
        (simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ d).app (op ⦋0⦌)
          (SSet.yonedaEquiv (discreteNerveVertex A a)) := by
    have hD : discreteNerveVertex A a ≫ simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ d' =
        SSet.yonedaEquiv.symm ((simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ d).app (op ⦋0⦌)
          (SSet.yonedaEquiv (discreteNerveVertex A a))) := by
      rw [show simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ d' = D ≫ arrowEndpoint C 1 by
          rw [← Category.assoc, hq_inl],
        ← Category.assoc, discreteNerveVertex_comp_discreteDiagram,
        arrowEndpoint_of_point, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        edgeEndpointPoint_one, SSet.Edge.δ_zero_yonedaEquiv_symm]
    rw [← SSet.yonedaEquiv_comp, hD, Equiv.apply_symm_apply]
  let ι' : ∀ a : A, SSet.Edge
      ((simplicialJoinInl (nerve (Discrete A)) Δ[0] ≫ d).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex A a)))
      (SSet.yonedaEquiv (simplicialJoinInr (nerve (Discrete A)) Δ[0] ≫ d')) :=
    fun a ↦ (joinConeLeg d' (SSet.yonedaEquiv (discreteNerveVertex A a))).ofEq (hX a) rfl
  have hPull (a : A) :
      InfinitySubobject.pullback hUA.1 (ι' a) (InfinitySubobject.mk M') = S a := by
    rw [← hm a]
    refine pullback_mk_eq_mk_of_isCartesianEdge hUA.1 (ι' a) M' (m a)
      (F := DisjointCoproductPullback.summand q a)
      (TruncatedCoproductMorphisms.isCartesian_summand hColimA hInitial hPushouts
        hUnivInitial hUA hDis q h₀ h₁ a) ?_ ?_ ?_
    · change DisjointCoproductPullback.summand q a ≫ arrowEndpoint C 1 =
        SSet.yonedaEquiv.symm (joinConeLeg d' (SSet.yonedaEquiv (discreteNerveVertex A a))).edge
      rw [yonedaEquiv_symm_joinConeLeg_discreteNerveVertex_edge,
        DisjointCoproductPullback.summand, DisjointCoproductPullback.summand,
        Category.assoc, Category.assoc]
    · rw [DisjointCoproductPullback.summand_target]
      change arrowVertexEquiv C (TruncatedCoproductMorphisms.apexVertex q) =
        SSet.yonedaEquiv.symm (arrowVertexEdge (TruncatedCoproductMorphisms.apexVertex q)).edge
      rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
    · change arrowVertexEquiv C (TruncatedCoproductMorphisms.summandVertex q a) = _
      rw [hSummandV a, Equiv.apply_symm_apply]
  obtain ⟨e, he⟩ := hd.exists_edge_comp_joinConeLeg ι'
  refine ⟨InfinitySubobject.pullback hUA.1 e (InfinitySubobject.mk M'), funext fun a ↦ ?_⟩
  rw [pullbackSummands_apply]
  have hcomp := DFunLike.congr_fun (InfinitySubobject.pullback_comp hUA.1 (he a))
    (InfinitySubobject.mk M')
  exact hcomp.symm.trans (hPull a)

/-- **HTT Remark 6.2.3.9: `θ : Sub(∐ X_a) → ∏ Sub(X_a)` is bijective when coproducts are
disjoint.** -/
theorem bijective_pullbackSummands
    (hColimA : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hInitial : HasInitialObject C) (hPushouts : AdmitsPushouts C)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) C)
    (hUA : HasUniversalColimitsOfShape (nerve (Discrete A)) C)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts C)
    {d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C} (hd : IsCoproductDiagram d) :
    Function.Bijective (InfinitySubobject.pullbackSummands hUA.1 d) :=
  ⟨injective_pullbackSummands hUA hColimA hd,
    surjective_pullbackSummands hColimA hInitial hPushouts hUnivInitial hUA hDis hd⟩

/-- **HTT Remark 6.2.3.9: `θ : Sub(∐ X_a) ≃o ∏ Sub(X_a)` is an order isomorphism when coproducts
are disjoint.** -/
@[expose]
def pullbackSummandsOrderIso
    (hColimA : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hInitial : HasInitialObject C) (hPushouts : AdmitsPushouts C)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) C)
    (hUA : HasUniversalColimitsOfShape (nerve (Discrete A)) C)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts C)
    {d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C} (hd : IsCoproductDiagram d) :
    InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d)) ≃o
      ((a : A) → InfinitySubobject ((simplicialJoinInl _ Δ[0] ≫ d).app (op ⦋0⦌)
        (SSet.yonedaEquiv (discreteNerveVertex A a)))) where
  toEquiv := Equiv.ofBijective (InfinitySubobject.pullbackSummands hUA.1 d)
    (bijective_pullbackSummands hColimA hInitial hPushouts hUnivInitial hUA hDis hd)
  map_rel_iff' := pullbackSummands_le_pullbackSummands_iff hUA hColimA hd

@[simp]
theorem pullbackSummandsOrderIso_apply
    (hColimA : ∀ d : nerve (Discrete A) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hInitial : HasInitialObject C) (hPushouts : AdmitsPushouts C)
    (hUnivInitial : HasUniversalColimitsOfShape (⊥_ SSet.{u}) C)
    (hUA : HasUniversalColimitsOfShape (nerve (Discrete A)) C)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts C)
    {d : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C} (hd : IsCoproductDiagram d)
    (S : InfinitySubobject (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d))) :
    pullbackSummandsOrderIso hColimA hInitial hPushouts hUnivInitial hUA hDis hd S =
      InfinitySubobject.pullbackSummands hUA.1 d S :=
  rfl

end InfinitySubobject

end

end HigherToposTheory
