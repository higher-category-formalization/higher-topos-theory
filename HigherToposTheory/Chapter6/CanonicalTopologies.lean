module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
public import HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.SquareShapeComparison
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Canonical topologies

[HTT §6.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=613) (April 9, 2017):
Definition 6.2.4.1 and Proposition 6.2.4.2 (PDF pp. 613–614, printed pp. 595–596).

- **HTT Definition 6.2.4.1**: `IsCanonicalCovering.{w} F S`. For `F : C ⟶ X` and a sieve `S` on
  an object `c`, there are a family of morphisms `g a : x a → c` of `S` indexed by a `w`-small
  set `A`, a coproduct diagram of the `F (x a)` in `X`, and an effective epimorphism from the
  coproduct to `F c` restricting to `F (g a)` on the summand at `a`, up to homotopy. Sieves are
  taken in the homotopy category `hC`; `sieveEquivObjectSieve` (HTT Remark 6.2.2.3) identifies
  them with the sieves `ObjectSieve c` of HTT Definition 6.2.2.1.
- `isCanonicalCovering_iff_forall_isIso`: when `C` is `w`-small and `X` has universal `w`-small
  coproducts, `S` is a canonical covering exactly when every monomorphism into `F c` through
  which `F g` factors for all `g ∈ S` is an equivalence. So, under these hypotheses, the
  definition does not depend on the family, the coproduct or the induced map.
- **HTT Proposition 6.2.4.2**: `canonicalInfinityGrothendieckTopology`, an
  `InfinityGrothendieckTopology C` whose covering sieves are the canonical coverings
  (`mem_canonicalInfinityGrothendieckTopology_iff`). It is the transport along
  `infinityGrothendieckTopologyEquivHomotopy` of the Grothendieck topology
  `canonicalHomotopyGrothendieckTopology` on `hC`
  (`infinityGrothendieckTopologyEquivHomotopy_canonicalInfinityGrothendieckTopology`). This is not
  Mathlib's canonical topology `Sheaf.canonicalTopology` of a category: it depends on `F`.
- Shared lemmas.
  - `isEffectiveEpimorphism_iff_forall_isIso`: a morphism is an effective epimorphism exactly
    when every monomorphism through which it factors is an equivalence.
  - `isEffectiveEpimorphism_iff_forall_joinConeLeg_comp`: for a colimit cone with legs `ι_k`
    and a map `φ` out of its cone point, `φ` is an effective epimorphism exactly when every
    monomorphism through which every `φ ∘ ι_k` factors is an equivalence.
  - `exists_edge_joinConeLeg_comp_of_isColimitDiagram`: the map from the cone point of a colimit
    cone to the cone point of another cone over the same diagram, with its triangles.
  - `edgeFamilyCone`: the cone `N(A) ⋆ Δ⁰ ⟶ C` given by a family of edges with a common target.

**Hypotheses.** HTT asks for a small ∞-category `C` with finite limits, a semitopos `X` and a left
exact `F`. As elsewhere in the Book (`spaces.{u} : SSet.{u+1}`, ledger 1.2.16.4), the large
∞-categories live in a universe `v` and smallness is measured by a second universe `w` (`v = u+1`,
`w = u` for `spaces.{u}`; `w = v` is allowed). Here:
- `C : SSet.{v}` is a quasicategory with pullbacks (`IsCartesianFibration (arrowEndpoint C 1)`),
  and it is small: `FunctorToTypes.Small.{w} C`, every set of simplices is `w`-small. Only the
  `w`-smallness of the edges of `C` is used. A final object of `C` is not used.
- `F` carries pullback squares to pullback squares. This is the only part of left exactness that
  is used; `IsLeftExact.isPullbackSquare_comp` derives it from `IsLeftExact F`.
- `X : SSet.{v}` is a quasicategory with universal `N(Δ)ᵒᵖ`-indexed colimits (which include
  pullbacks), universal coproducts indexed by every `w`-small set `A : Type v` (colimits of shape
  `N(A)`, with cones on `N(A) ⋆ Δ⁰`), and all colimits of these shapes. A semitopos has these:
  it is presentable, so it has all small colimits, and its colimits are universal (HTT Definition
  6.2.3.1). Effectiveness of groupoids is not used.
- Coproducts are only asked for `w`-small index sets. Asking for coproducts indexed by every type
  of the universe of `X` would force the homotopy category of `X` to be thin (Freyd's argument;
  in fact `X` is then essentially a poset). Choosing `w` at least `v`, for example `w = v`, makes
  every `A : Type v` `w`-small and so returns to this degenerate case; the intended choice is
  `v = w + 1`.

**Route.** The printed proof of transitivity uses HTT Corollary 6.2.3.11 (coproducts of effective
epimorphisms) on a doubly indexed coproduct. Here all three axioms are proved in the subobject
form of `isCanonicalCovering_iff_forall_isIso`. The maximal sieve covers because the identity
factors through no proper monomorphism. Transitivity pulls a monomorphism back along `F h` for each
`h ∈ S`. Pullback stability follows the printed argument: the base change of the effective
epimorphism along `F g` (HTT Remark 6.2.3.8), universality of coproducts, and `F` applied to
pullback squares of `C`.

Private Book declarations reached through `import all`: from `Chapter6/InfinitySubobjects`,
`IsMonoPullbackSquare`, `exists_isMonoPullbackSquare`, `pullbackEdge`, `pullbackSourceEdge`, their
lemmas, `pullback_square`, `exists_lift_of_isPullbackSquare`, `src_eq_of_edge_eq`,
`tgt_eq_of_edge_eq`, `homMk_eq_of_edge_eq`, `isMonomorphism_congr` and
`isColimitDiagram_outer_of_isEquivalenceEdge`; from `Chapter6/CechMonomorphism`, the join-edge
face lemmas; `arrowEndpoint_of_point` (`Chapter6/UniversalColimits`); and
`isIso_homMk_of_edge_eq` (`Chapter5/FactorizationSystems`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe w v u

namespace HigherToposTheory

noncomputable section

/-! ### Homotopy classes of edges with equal simplices -/

/-- A relation `[e₁] ≫ [e₂] = [e₃]` in the homotopy category depends only on the underlying
simplices of the three edges. -/
private theorem homMk_comp_homMk_congr {X : SSet.{u}} {a b t a' b' t' : X _⦋0⦌}
    {e₁ : X.Edge a b} {e₂ : X.Edge b t} {e₃ : X.Edge a t}
    {f₁ : X.Edge a' b'} {f₂ : X.Edge b' t'} {f₃ : X.Edge a' t'}
    (h₁ : e₁.edge = f₁.edge) (h₂ : e₂.edge = f₂.edge) (h₃ : e₃.edge = f₃.edge)
    (h : homMk e₁ ≫ homMk e₂ = homMk e₃) : homMk f₁ ≫ homMk f₂ = homMk f₃ := by
  obtain rfl := src_eq_of_edge_eq h₁
  obtain rfl := tgt_eq_of_edge_eq h₁
  obtain rfl := tgt_eq_of_edge_eq h₂
  rwa [← SSet.Edge.ext h₁, ← SSet.Edge.ext h₂, ← SSet.Edge.ext h₃]

/-- Whether an edge factors through a fixed edge in the homotopy category depends only on its
underlying simplex. -/
private theorem exists_comp_homMk_congr {X : SSet.{u}} {a a' b t : X _⦋0⦌}
    {e : X.Edge a t} {e' : X.Edge a' t} (he : e.edge = e'.edge) {n : X.Edge b t}
    (h : ∃ k : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b, k ≫ homMk n = homMk e) :
    ∃ k : HomotopyCategory.mk a' ⟶ HomotopyCategory.mk b, k ≫ homMk n = homMk e' := by
  obtain rfl := src_eq_of_edge_eq he
  rwa [← SSet.Edge.ext he]

/-- The variant of `exists_comp_homMk_congr` for a composite of two edges. -/
private theorem exists_comp_comp_congr {X : SSet.{u}} {a b a' b' s t : X _⦋0⦌}
    {e₁ : X.Edge a b} {e₂ : X.Edge b t} {f₁ : X.Edge a' b'} {f₂ : X.Edge b' t}
    (h₁ : e₁.edge = f₁.edge) (h₂ : e₂.edge = f₂.edge) {n : X.Edge s t}
    (h : ∃ k : HomotopyCategory.mk a ⟶ HomotopyCategory.mk s, k ≫ homMk n = homMk e₁ ≫ homMk e₂) :
    ∃ k : HomotopyCategory.mk a' ⟶ HomotopyCategory.mk s, k ≫ homMk n = homMk f₁ ≫ homMk f₂ := by
  obtain rfl := src_eq_of_edge_eq h₁
  obtain rfl := tgt_eq_of_edge_eq h₁
  rwa [← SSet.Edge.ext h₁, ← SSet.Edge.ext h₂]

/-- A lift through an edge, in the homotopy category, depends only on the underlying simplex of
that edge. -/
private theorem exists_lift_congr {X : SSet.{u}} {z s s' t : X _⦋0⦌} {e : X.Edge s t}
    {e' : X.Edge s' t} (he : e.edge = e'.edge)
    {b : HomotopyCategory.mk z ⟶ HomotopyCategory.mk t}
    (h : ∃ χ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk s, χ ≫ homMk e = b) :
    ∃ χ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk s', χ ≫ homMk e' = b := by
  obtain rfl := src_eq_of_edge_eq he
  rwa [← SSet.Edge.ext he]

/-! ### Effective epimorphisms and monomorphisms -/

/-- **Effective epimorphisms through monomorphisms.** Let `C` have universal `N(Δ)ᵒᵖ`-indexed
colimits (hence pullbacks) and all `N(Δ)ᵒᵖ`-indexed colimits. A morphism `f : c → d` is an
effective epimorphism exactly when every monomorphism into `d` through which `f` factors, in the
homotopy category, is an equivalence.

`⇒`: if `f` factors through `m`, then `f^* [m] = ⊤ = f^* ⊤`, and `f^*` is injective by HTT
Proposition 6.2.3.10, so `[m] = ⊤`. `⇐`: the colimit `V → d` of the Čech groupoid of `f` is a
monomorphism through which `f` factors (HTT Proposition 6.2.3.4), hence an equivalence, so the Čech
nerve of `f` is a colimit diagram. This direction follows the proof of
`isEffectiveEpimorphism_of_injective_pullback`. -/
theorem isEffectiveEpimorphism_iff_forall_isIso {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    IsEffectiveEpimorphism f ↔ ∀ m : InfinityMonoOver d,
      (∃ k : HomotopyCategory.mk c ⟶ HomotopyCategory.mk m.source, k ≫ homMk m.hom = homMk f) →
        IsIso (homMk m.hom) := by
  refine ⟨fun hf m hm ↦ ?_, fun h ↦ ?_⟩
  · have htop : InfinitySubobject.pullback hU.1 f (InfinitySubobject.mk m) =
        InfinitySubobject.pullback hU.1 f ⊤ := by
      rw [InfinitySubobject.pullback_top, InfinitySubobject.pullback_mk]
      exact le_antisymm le_top (InfinitySubobject.mk_le_mk.2
        (InfinityMonoOver.id_le_pullback hU.1 f hm))
    have hM := InfinitySubobject.mk_eq_mk.1
      ((InfinitySubobject.injective_pullback hU hColim hf htop).trans InfinitySubobject.top_eq)
    exact InfinityMonoOver.isIso_of_id_le hU.1 m hM.2
  · obtain ⟨W, hW⟩ := exists_isCechNerveOf_of_hasPullbacks hU.1 f
    let N := augmentedSimplicialObjectConeEquiv C W
    let L := simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ N
    obtain ⟨v, hv⟩ := hColim L
    let ψ := (simplicialUndercategoryVertexEquiv L v).val
    have hψ : IsColimitDiagram ψ := (isInfinityColimit_iff_isColimitDiagram L v).1 hv
    obtain ⟨Φ, hΦin, hΦout⟩ := CechTruncation.exists_of_isColimitDiagram hψ N
      (simplicialUndercategoryVertexEquiv L v).property.symm
    have hΦ : IsColimitDiagram (simplicialJoinInl _ Δ[0] ≫ Φ) := hΦin ▸ hψ
    obtain ⟨htr, hiff⟩ := CechTruncation.isTruncation_of_isCechNerveOf hU hColim hW hΦ hΦout
    obtain ⟨hd, hbase⟩ :=
      CechTruncation.base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf hW hΦout
    subst hd
    let p₀ := CechTruncation.apexEdgeToTarget Φ
    have hp₀ : IsMonomorphism p₀ :=
      (isMonomorphism_congr (e := SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)))
        (e' := p₀) rfl).1 ((CechTruncation.isTruncatedObject_apex_iff Φ).1 htr)
    obtain ⟨e⟩ := (hiff htr).1 ⟨SSet.Edge.id _⟩
    rw [hbase, CechTruncation.apex_eq_overcategoryVertex] at e
    have hiso := h ⟨_, p₀, hp₀⟩ (exists_comp_eq_of_edge_overcategoryVertex e)
    have he : IsEquivalenceEdge (CechTruncation.apexEdge Φ) :=
      isIso_homMk_of_edge_eq _ _ (by rw [SSet.Edge.mk'_edge]; rfl) hiso
    refine ⟨W, hW, ?_⟩
    have := isColimitDiagram_outer_of_isEquivalenceEdge hΦ he
    rwa [hΦout] at this

/-! ### Maps out of a colimit cone -/

/-- The edge `overVertexEdgeStruct t v` at the vertex `v = overcategoryVertex f` of `C_{/t}` is
`f`. -/
private theorem overVertexEdgeStruct_overcategoryVertex_edge {C : SSet.{u}} {a t : C _⦋0⦌}
    (f : C.Edge a t) {v : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hv : v = overcategoryVertex f) : (overVertexEdgeStruct t v).edge = f.edge := by
  subst hv
  change SSet.yonedaEquiv (overVertexEdge t (overcategoryVertex f)) = f.edge
  rw [overVertexEdge, simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc,
    Equiv.apply_symm_apply]

/-- The leg at `k` of the inner cone of `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C`, followed by the edge from the
inner to the outer cone point, is the leg at `k` of the outer cone, in the homotopy category. The
witness is the edge of the diagram over the outer cone point given by the leg at `k`. -/
private theorem exists_joinConeLeg_comp_apexEdgeToTarget {K C : SSet.{u}}
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (k : K _⦋0⦌) :
    homMk ((joinConeLeg (CechTruncation.overDiagram Φ) k).map
        (simplicialOvercategoryProjection _)) ≫
      homMk (overVertexEdgeStruct _ (CechTruncation.apex Φ)) =
      homMk (overVertexEdgeStruct _ (CechTruncation.base Φ k)) :=
  overEdge_comp_homMk _ (joinConeLeg (CechTruncation.overDiagram Φ) k)

/-- **The map induced on cone points.** Let `ψ : K ⋆ Δ⁰ ⟶ C` be a colimit diagram and `c` a cone
over the same diagram. There is an edge `φ` from the cone point of `ψ` to the cone point of `c`
such that, for every vertex `k` of `K`, the leg of `c` at `k` is the leg of `ψ` at `k` followed by
`φ`, in the homotopy category. The leg of `ψ` appears as an edge `ℓ` with the same simplex, typed
with the source of the leg of `c`.

The edge `φ` and the triangles come from a diagram `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` with inner cone `ψ`
and outer cone `c` (`CechTruncation.exists_of_isColimitDiagram`): each triangle is the image of
the leg of `Φ` regarded as a diagram over the outer cone point. -/
theorem exists_edge_joinConeLeg_comp_of_isColimitDiagram {K C : SSet.{u}} [C.Quasicategory]
    {ψ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hψ : IsColimitDiagram ψ)
    (h : simplicialJoinInl K Δ[0] ≫ c = simplicialJoinInl K Δ[0] ≫ ψ) :
    ∃ φ : C.Edge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ ψ))
        (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c)),
      ∀ k : K _⦋0⦌, ∃ ℓ : C.Edge ((simplicialJoinInl K Δ[0] ≫ c).app _ k)
          (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ ψ)),
        ℓ.edge = (joinConeLeg ψ k).edge ∧ homMk ℓ ≫ homMk φ = homMk (joinConeLeg c k) := by
  obtain ⟨Φ, rfl, rfl⟩ := CechTruncation.exists_of_isColimitDiagram hψ c h
  have hsrc : C.δ 1 (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)) =
      SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ simplicialJoinInl _ Δ[0] ≫ Φ) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, CechTruncation.apexEdge, ← Category.assoc,
      ← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv,
      simplicialJoinInl_naturality, Category.assoc]
  have htgt : CechTruncation.target Φ = SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫
      simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ) := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  refine ⟨(CechTruncation.apexEdgeToTarget Φ).ofEq hsrc htgt, fun k ↦ ?_⟩
  have hℓ := (joinConeLeg (simplicialJoinInl _ Δ[0] ≫ Φ) k).src_eq
  refine ⟨SSet.Edge.mk (joinConeLeg (simplicialJoinInl _ Δ[0] ≫ Φ) k).edge
    (hℓ.trans (by rw [h])) (joinConeLeg (simplicialJoinInl _ Δ[0] ≫ Φ) k).tgt_eq, rfl, ?_⟩
  refine homMk_comp_homMk_congr ?_ ?_ ?_ (exists_joinConeLeg_comp_apexEdgeToTarget Φ k)
  · rw [SSet.Edge.map_edge, joinConeLeg_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
      CechTruncation.overDiagram_projection]
    rfl
  · exact overVertexEdgeStruct_overcategoryVertex_edge _
      (CechTruncation.apex_eq_overcategoryVertex Φ)
  · rw [overVertexEdgeStruct_overcategoryVertex_edge _
      (CechTruncation.base_eq_overcategoryVertex Φ k), joinConeLeg_edge]
    change SSet.yonedaEquiv (CechTruncation.baseEdge Φ k) = _
    rw [CechTruncation.baseEdge, joinConeLegMap, Category.assoc, ← Category.assoc
      (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp, Category.comp_id]

/-! ### Effective epimorphisms out of a colimit cone -/

/-- **Effective epimorphisms out of a colimit cone.** Let `C` have universal `N(Δ)ᵒᵖ`-indexed
colimits, universal `K`-indexed colimits, and all colimits of these two shapes. Let
`ψ : K ⋆ Δ⁰ ⟶ C` be a colimit diagram with cone point `Q` and legs `ι_k`, and let `φ : Q → t`.
Then `φ` is an effective epimorphism exactly when every monomorphism into `t` through which every
composite `φ ∘ ι_k` factors is an equivalence.

When `ψ` is a coproduct diagram of objects `X_α`, this says that the map `∐ X_α → t` induced by
maps `g_α : X_α → t` is an effective epimorphism exactly when every monomorphism through which all
`g_α` factor is an equivalence. In particular the condition does not depend on the chosen
coproduct.

`isEffectiveEpimorphism_iff_forall_isIso` reduces the claim to the following: `φ` factors through
a monomorphism `m` as soon as every `φ ∘ ι_k` does. Indeed, `id ≤ φ^* m` can be checked after
pulling back along every leg (`InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le`, from the
proof of HTT Lemma 6.2.3.13). Only this direction uses universal `K`-indexed colimits. -/
theorem isEffectiveEpimorphism_iff_forall_joinConeLeg_comp {K C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    (hUK : HasUniversalColimitsOfShape K C) (hColimK : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {ψ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hψ : IsColimitDiagram ψ) {t : C _⦋0⦌}
    (φ : C.Edge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ ψ)) t) :
    IsEffectiveEpimorphism φ ↔ ∀ m : InfinityMonoOver t,
      (∀ k : K _⦋0⦌, ∃ h : HomotopyCategory.mk ((simplicialJoinInl K Δ[0] ≫ ψ).app _ k) ⟶
          HomotopyCategory.mk m.source, h ≫ homMk m.hom = homMk (joinConeLeg ψ k) ≫ homMk φ) →
        IsIso (homMk m.hom) := by
  rw [isEffectiveEpimorphism_iff_forall_isIso hU hColim]
  refine forall_congr' fun m ↦ imp_congr_left ⟨fun ⟨k, hk⟩ x ↦
    ⟨homMk (joinConeLeg ψ x) ≫ k, by rw [Category.assoc, hk]⟩, fun h ↦ ?_⟩
  have hle : InfinityMonoOver.id _ ≤ InfinityMonoOver.pullback hU.1 φ m :=
    InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le hUK hColimK hψ fun x ↦
      (InfinityMonoOver.le_id _).trans (InfinityMonoOver.id_le_pullback hU.1 _
        ((InfinityMonoOver.exists_comp_pullback_iff hU.1 φ m _).2 (h x)))
  obtain ⟨k, hk⟩ := (InfinityMonoOver.le_pullback_iff hU.1 φ m _).1 hle
  exact ⟨k, hk.trans (by simp [InfinityMonoOver.id])⟩

/-! ### Cones from families of edges -/

/-- Every vertex of `N(Discrete A)` is the vertex at some `a : A`. -/
private theorem exists_discreteNerveVertex_eq {A : Type u} (k : (nerve (Discrete A)) _⦋0⦌) :
    ∃ a : A, SSet.yonedaEquiv (discreteNerveVertex A a) = k := by
  let k' : ComposableArrows (Discrete A) 0 := k
  refine ⟨(k'.obj 0).as, (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans ?_⟩
  exact CategoryTheory.Functor.ext (fun i ↦ by fin_cases i; rfl)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Maps out of `N(Discrete A)` agree when they agree on every vertex. -/
private theorem discreteNerve_hom_ext {A : Type u} {X : SSet.{u}} {f g : nerve (Discrete A) ⟶ X}
    (h : ∀ a, f.app _ (SSet.yonedaEquiv (discreteNerveVertex A a)) =
      g.app _ (SSet.yonedaEquiv (discreteNerveVertex A a))) : f = g := by
  rw [← cancel_epi (discreteNerveIsoCoproduct A).inv]
  refine Sigma.hom_ext _ _ fun a ↦ ?_
  rw [← Category.assoc, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, h a]

/-- **The cone of a family of edges.** For edges `g a : x a → t` indexed by a set `A`, the map
`N(A) ⋆ Δ⁰ ⟶ C` with cone point `t` and leg `g a` at `a`: the diagram `N(A) ⟶ C_{/t}` of the
objects `g a` (`discreteDiagram`), read as a map into `C`. -/
@[expose]
def edgeFamilyCone {A : Type u} {C : SSet.{u}} {t : C _⦋0⦌} {x : A → C _⦋0⦌}
    (g : ∀ a, C.Edge (x a) t) : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ C :=
  (simplicialOvercategoryHomEquiv (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) _
    (discreteDiagram fun a ↦ overcategoryVertex (g a))).val

theorem simplicialJoinInr_comp_edgeFamilyCone {A : Type u} {C : SSet.{u}} {t : C _⦋0⦌}
    {x : A → C _⦋0⦌} (g : ∀ a, C.Edge (x a) t) :
    simplicialJoinInr _ Δ[0] ≫ edgeFamilyCone g = SSet.const t :=
  (simplicialOvercategoryHomEquiv (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) _
    (discreteDiagram fun a ↦ overcategoryVertex (g a))).property

/-- The cone point of `edgeFamilyCone g` is `t`. -/
theorem yonedaEquiv_simplicialJoinInr_comp_edgeFamilyCone {A : Type u} {C : SSet.{u}}
    {t : C _⦋0⦌} {x : A → C _⦋0⦌} (g : ∀ a, C.Edge (x a) t) :
    SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ edgeFamilyCone g) = t := by
  rw [simplicialJoinInr_comp_edgeFamilyCone, SSet.yonedaEquiv_const]

/-- The leg of `edgeFamilyCone g` at `a` is `g a`. -/
theorem joinConeLeg_edgeFamilyCone_edge {A : Type u} {C : SSet.{u}} {t : C _⦋0⦌}
    {x : A → C _⦋0⦌} (g : ∀ a, C.Edge (x a) t) (a : A) :
    (joinConeLeg (edgeFamilyCone g) (SSet.yonedaEquiv (discreteNerveVertex A a))).edge =
      (g a).edge := by
  have hv : (SSet.const (SSet.yonedaEquiv (discreteNerveVertex A a)) : (Δ[0] : SSet.{u}) ⟶ _) =
      discreteNerveVertex A a := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [joinConeLeg_edge, joinConeLegMap, Category.assoc, edgeFamilyCone,
    ← simplicialOvercategoryHomEquiv_naturality, hv, discreteNerveVertex_comp_discreteDiagram,
    ← simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc,
    Equiv.apply_symm_apply]

/-- The value of `edgeFamilyCone g` at the vertex `a` is `x a`. -/
theorem edgeFamilyCone_app_discreteNerveVertex {A : Type u} {C : SSet.{u}} {t : C _⦋0⦌}
    {x : A → C _⦋0⦌} (g : ∀ a, C.Edge (x a) t) (a : A) :
    (simplicialJoinInl _ Δ[0] ≫ edgeFamilyCone g).app _
      (SSet.yonedaEquiv (discreteNerveVertex A a)) = x a :=
  src_eq_of_edge_eq (joinConeLeg_edgeFamilyCone_edge g a)

/-! ### Pullbacks of colimit cones and of pullback squares -/

/-- **Factoring a base change through a monomorphism, leg by leg.** Let `C` have universal
`K`-indexed colimits and all `K`-indexed colimits, let `ψ : K ⋆ Δ⁰ ⟶ C` be a colimit diagram with
cone point `Q`, and let `q : Q' → Q`, `φ : Q' → t` and a monomorphism `m` into `t` be given.
Suppose that for every vertex `k` of `K` and every commutative square `a ≫ ι_k = b ≫ q` (with `ι_k`
the leg of `ψ`), the composite `b ≫ φ` factors through `m`. Then `φ` factors through `m`.

Pull `ψ` back along `q` (universality); its legs give such squares, so `id ≤ φ^* m` holds after
pulling back along each of them, and `InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le`
concludes. -/
private theorem exists_comp_of_forall_pullback_joinConeLeg {K C : SSet.{u}} [C.Quasicategory]
    (hUK : HasUniversalColimitsOfShape K C) (hColimK : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {ψ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hψ : IsColimitDiagram ψ) {Q' t : C _⦋0⦌}
    (q : C.Edge Q' (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ ψ))) (φ : C.Edge Q' t)
    (m : InfinityMonoOver t)
    (h : ∀ (k : K _⦋0⦌) {z : C _⦋0⦌}
      (a : HomotopyCategory.mk z ⟶ HomotopyCategory.mk ((simplicialJoinInl K Δ[0] ≫ ψ).app _ k))
      (b : HomotopyCategory.mk z ⟶ HomotopyCategory.mk Q'),
      a ≫ homMk (joinConeLeg ψ k) = b ≫ homMk q →
        ∃ n : HomotopyCategory.mk z ⟶ HomotopyCategory.mk m.source,
          n ≫ homMk m.hom = b ≫ homMk φ) :
    ∃ n : HomotopyCategory.mk Q' ⟶ HomotopyCategory.mk m.source, n ≫ homMk m.hom = homMk φ := by
  let vq := (arrowVertexEquiv C).symm (SSet.yonedaEquiv.symm q.edge)
  obtain ⟨β, hβ, hβt, hβa, hβs⟩ := exists_isCartesianTransformation_isColimitDiagram hUK hColimK
    hψ (SSet.const vq) (by
      rw [arrowEndpoint_of_point, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
        edgeEndpointPoint_one, SSet.Edge.δ_zero_yonedaEquiv_symm, Equiv.symm_apply_apply])
  have hF (k : K _⦋0⦌) : IsMonoPullbackSquare (joinConeLegMap k ≫ β) (joinConeLeg ψ k) q := by
    refine ⟨(isCartesianTransformation_iff_cartesianEdges β).1 hβ _, ?_, ?_⟩
    · rw [Category.assoc, hβt, yonedaEquiv_symm_joinConeLeg_edge]
    · rw [← Category.assoc, CechTruncation.δ_zero_comp_joinEdge, hβa, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply]
  have hQ : SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ β ≫ arrowEndpoint C 0) = Q' := by
    have he : (arrowVertexEdge vq).edge = q.edge := by
      rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [← Category.assoc, hβa, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact src_eq_of_edge_eq he
  have hk (k : K _⦋0⦌) : ∃ n : HomotopyCategory.mk
      ((simplicialJoinInl K Δ[0] ≫ β ≫ arrowEndpoint C 0).app _ k) ⟶
        HomotopyCategory.mk m.source, n ≫ homMk m.hom =
      homMk (joinConeLeg (β ≫ arrowEndpoint C 0) k) ≫ homMk (φ.ofEq hQ.symm rfl) := by
    refine exists_comp_comp_congr (e₁ := pullbackSourceEdge (hF k)) (e₂ := φ)
      (f₂ := φ.ofEq hQ.symm rfl) ?_ rfl
      (h k _ _ (pullback_square (hF k)).symm)
    rw [pullbackSourceEdge_edge, joinConeLeg_edge, Category.assoc]
  have hle : InfinityMonoOver.id _ ≤ InfinityMonoOver.pullback hUK.1 (φ.ofEq hQ.symm rfl) m :=
    InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le hUK hColimK hβs fun k ↦
      (InfinityMonoOver.le_id _).trans (InfinityMonoOver.id_le_pullback hUK.1 _
        ((InfinityMonoOver.exists_comp_pullback_iff hUK.1 _ m _).2 (hk k)))
  obtain ⟨n, hn⟩ := (InfinityMonoOver.le_pullback_iff hUK.1 _ m _).1 hle
  exact exists_comp_homMk_congr (e := φ.ofEq hQ.symm rfl) (e' := φ) rfl
    ⟨n, hn.trans (by simp [InfinityMonoOver.id])⟩

/-- **Images of pullback squares.** Let `C` have pullbacks and let `F : C ⟶ X` carry pullback
squares to pullback squares. For edges `u : e → c` and `g : d → c` of `C` there is a pullback
square with sides `w : D → d` and `u' : D → e`, and its image under `F` has the universal property
of a pullback in the homotopy category of `X`: a commutative square `a ≫ F u = b ≫ F g` gives a
map `χ` with `χ ≫ F w = b`. -/
private theorem exists_pullback_lift_map {C X : SSet.{u}} [C.Quasicategory] [X.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {F : C ⟶ X}
    (hF : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    {e c d : C _⦋0⦌} (u : C.Edge e c) (g : C.Edge d c) :
    ∃ (D : C _⦋0⦌) (w : C.Edge D d) (u' : C.Edge D e), homMk u' ≫ homMk u = homMk w ≫ homMk g ∧
      ∀ {z : X _⦋0⦌} (a : HomotopyCategory.mk z ⟶ HomotopyCategory.mk (F.app _ e))
        (b : HomotopyCategory.mk z ⟶ HomotopyCategory.mk (F.app _ d)),
        a ≫ homMk (u.map F) = b ≫ homMk (g.map F) →
          ∃ χ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk (F.app _ D),
            χ ≫ homMk (w.map F) = b := by
  obtain ⟨E, hE⟩ := exists_isMonoPullbackSquare hC g u
  refine ⟨_, pullbackEdge hE, pullbackSourceEdge hE, pullback_square hE, fun a b hab ↦ ?_⟩
  have hδ (i : Fin 2) : arrowVertexEquiv X
      (SSet.yonedaEquiv (stdSimplex.δ i ≫ E ≫ (ihom (Δ[1] : SSet.{u})).map F)) =
      arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ i ≫ E)) ≫ F := by
    rw [arrowVertexEquiv_δ_comp, arrowVertexEquiv_δ_comp, uncurry_natural_right, Category.assoc]
  have hE' : IsMonoPullbackSquare (E ≫ (ihom (Δ[1] : SSet.{u})).map F) (g.map F) (u.map F) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_natural_right]
      exact hF _ ((isCartesianEdge_arrowTarget_iff_isPullbackSquare E).1 hE.1)
    · rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc, hE.2.1,
        SSet.yonedaEquiv_symm_comp, SSet.Edge.map_edge]
    · rw [hδ, hE.2.2, SSet.yonedaEquiv_symm_comp, SSet.Edge.map_edge]
  refine exists_lift_congr ?_ (exists_lift_of_isPullbackSquare hE' b a hab)
  rw [pullbackEdge_edge, hδ, SSet.yonedaEquiv_comp, SSet.Edge.map_edge, pullbackEdge_edge]

/-! ### HTT Definition 6.2.4.1 -/

/-- **HTT Definition 6.2.4.1 (canonical coverings).** Let `F : C ⟶ X` be a map of simplicial sets
and `c` an object of `C`. A sieve `S` on `c`, given as a sieve on `c` in the homotopy category
`hC` (an order isomorphism `sieveEquivObjectSieve c` identifies these with the sieves of HTT
Definition 6.2.2.1, Remark 6.2.2.3), is a *canonical covering relative to `F`* when there are a
family of morphisms `g a : x a → c` of `S`, indexed by a `w`-small set `A : Type v` (HTT's
families are small collections), and

* a coproduct diagram `ψ : N(A) ⋆ Δ⁰ ⟶ X` whose summand at `a` is `F (x a)`, with cone point
  `∐ F (x a)` and legs `ι_a`, and
* an effective epimorphism `φ : ∐ F (x a) → F c`

such that `φ` is the induced map: `φ ∘ ι_a` is homotopic to `F (g a)` for every `a`. The leg
`ι_a` appears as an edge `ℓ` with the simplex of the leg and with source `F (x a)`.

When `X` has universal `N(Δ)ᵒᵖ`-indexed colimits and universal `w`-small coproducts, and all
colimits of these shapes, whether `φ` is an effective epimorphism depends only on these triangles
(`isEffectiveEpimorphism_iff_forall_joinConeLeg_comp`). By `isCanonicalCovering_iff_forall_isIso`,
being a canonical covering does not depend on the chosen family, coproduct or induced map when
`C` is `w`-small and `X` has universal `w`-small coproducts. -/
@[expose]
def IsCanonicalCovering {C X : SSet.{v}} (F : C ⟶ X) {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) : Prop :=
  ∃ (A : Type v) (_ : Small.{w} A) (x : A → C _⦋0⦌) (g : ∀ a, C.Edge (x a) c),
    (∀ a, S.arrows (homMk (g a))) ∧
    ∃ ψ : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{v}) ⟶ X, IsCoproductDiagram ψ ∧
      simplicialJoinInl _ Δ[0] ≫ ψ = discreteDiagram (fun a ↦ F.app _ (x a)) ∧
      ∃ φ : X.Edge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ ψ)) (F.app _ c),
        IsEffectiveEpimorphism φ ∧
        ∀ a, ∃ ℓ : X.Edge (F.app _ (x a)) (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ ψ)),
          ℓ.edge = (joinConeLeg ψ (SSet.yonedaEquiv (discreteNerveVertex A a))).edge ∧
            homMk ℓ ≫ homMk φ = homMk ((g a).map F)

/-- The subobject form of a canonical covering: every monomorphism into `F c` through which
`F g` factors for every `g ∈ S` is an equivalence. -/
private def IsSubobjectCovering {C X : SSet.{v}} [X.Quasicategory] (F : C ⟶ X) {c : C _⦋0⦌}
    (S : Sieve (HomotopyCategory.mk c)) : Prop :=
  ∀ m : InfinityMonoOver (F.app _ c),
    (∀ (y : C _⦋0⦌) (g : C.Edge y c), S.arrows (homMk g) →
      ∃ h : HomotopyCategory.mk (F.app _ y) ⟶ HomotopyCategory.mk m.source,
        h ≫ homMk m.hom = homMk (g.map F)) → IsIso (homMk m.hom)

/-- **Canonical coverings through subobjects.** Let `C` be `w`-small, and let `X` have universal
`N(Δ)ᵒᵖ`-indexed colimits and universal coproducts indexed by `w`-small sets `A : Type v`, and
all colimits of these shapes. A sieve
`S` on `c` is a canonical covering relative to `F` exactly when every monomorphism into `F c`
through which `F g` factors for every morphism `g` of `S` is an equivalence.

`⇒` is `isEffectiveEpimorphism_iff_forall_joinConeLeg_comp` for the coproduct of the covering.
`⇐` takes for `A` the set of all edges `g : y → c` with `[g] ∈ S`, a coproduct of the `F y`, and
the map induced by the cone of the `F g` (`exists_edge_joinConeLeg_comp_of_isColimitDiagram`); it
is an effective epimorphism by `isEffectiveEpimorphism_iff_forall_isIso`. This set is `w`-small
because an edge is determined by its simplex in `C _⦋1⦌`. This direction uses only the existence
of coproducts. -/
theorem isCanonicalCovering_iff_forall_isIso {C X : SSet.{v}} [FunctorToTypes.Small.{w} C]
    [X.Quasicategory] (F : C ⟶ X)
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{v}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{v}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUA : ∀ (A : Type v) [Small.{w} A], HasUniversalColimitsOfShape (nerve (Discrete A)) X)
    (hColimA : ∀ (A : Type v) [Small.{w} A] (d : nerve (Discrete A) ⟶ X),
      ∃ c, IsInfinityColimit d c)
    {c : C _⦋0⦌} (S : Sieve (HomotopyCategory.mk c)) :
    IsCanonicalCovering.{w} F S ↔ ∀ m : InfinityMonoOver (F.app _ c),
      (∀ (y : C _⦋0⦌) (g : C.Edge y c), S.arrows (homMk g) →
        ∃ h : HomotopyCategory.mk (F.app _ y) ⟶ HomotopyCategory.mk m.source,
          h ≫ homMk m.hom = homMk (g.map F)) → IsIso (homMk m.hom) := by
  refine ⟨?_, fun hL ↦ ?_⟩
  · rintro ⟨A, hA, x, g, hg, ψ, hψ, -, φ, hφ, hℓ⟩ m hm
    refine (isEffectiveEpimorphism_iff_forall_joinConeLeg_comp hU hColim (hUA A) (hColimA A) hψ
      φ).1 hφ m fun k ↦ ?_
    obtain ⟨a, rfl⟩ := exists_discreteNerveVertex_eq k
    obtain ⟨ℓ, hℓe, hℓφ⟩ := hℓ a
    refine exists_comp_comp_congr (e₁ := ℓ) (e₂ := φ) (f₂ := φ) hℓe rfl ?_
    rw [hℓφ]
    exact hm _ (g a) (hg a)
  · let A := {p : (y : C _⦋0⦌) × C.Edge y c // S.arrows (homMk p.2)}
    -- `A` is small: an edge is determined by its simplex, an element of `C _⦋1⦌`.
    have : Small.{w} A := by
      have : Small.{w} (C _⦋1⦌) := inferInstance
      refine small_of_injective (f := fun p : A ↦ p.1.2.edge) fun p q h ↦ ?_
      obtain ⟨⟨y, e⟩, _⟩ := p
      obtain ⟨⟨y', e'⟩, _⟩ := q
      obtain rfl : y = y' := by rw [← e.src_eq, ← e'.src_eq]; exact congrArg _ h
      obtain rfl := SSet.Edge.ext h
      rfl
    let g : ∀ a : A, X.Edge (F.app _ a.1.1) (F.app _ c) := fun a ↦ a.1.2.map F
    obtain ⟨v, hv⟩ := hColimA A (simplicialJoinInl _ Δ[0] ≫ edgeFamilyCone g)
    have hψ : IsColimitDiagram (simplicialUndercategoryVertexEquiv _ v).val :=
      (isInfinityColimit_iff_isColimitDiagram _ v).1 hv
    have hψl := (simplicialUndercategoryVertexEquiv _ v).property
    obtain ⟨φ₀, hφ₀⟩ := exists_edge_joinConeLeg_comp_of_isColimitDiagram hψ hψl.symm
    let φ := φ₀.ofEq rfl (yonedaEquiv_simplicialJoinInr_comp_edgeFamilyCone g)
    have hleg (a : A) : ∃ ℓ : X.Edge (F.app _ a.1.1) (SSet.yonedaEquiv
        (simplicialJoinInr _ Δ[0] ≫ (simplicialUndercategoryVertexEquiv _ v).val)),
        ℓ.edge = (joinConeLeg (simplicialUndercategoryVertexEquiv _ v).val
          (SSet.yonedaEquiv (discreteNerveVertex A a))).edge ∧ homMk ℓ ≫ homMk φ = homMk (g a) := by
      obtain ⟨ℓ, hℓe, hℓφ⟩ := hφ₀ (SSet.yonedaEquiv (discreteNerveVertex A a))
      exact ⟨ℓ.ofEq (edgeFamilyCone_app_discreteNerveVertex g a) rfl, hℓe,
        homMk_comp_homMk_congr (e₁ := ℓ) (e₂ := φ₀)
          (e₃ := joinConeLeg (edgeFamilyCone g) (SSet.yonedaEquiv (discreteNerveVertex A a)))
          (f₂ := φ) (f₃ := g a) rfl rfl (joinConeLeg_edgeFamilyCone_edge g a) hℓφ⟩
    refine ⟨A, this, fun a ↦ a.1.1, fun a ↦ a.1.2, fun a ↦ a.2, _, hψ, ?_, φ, ?_, hleg⟩
    · rw [hψl]
      refine discreteNerve_hom_ext fun a ↦ ?_
      have h := congrArg SSet.yonedaEquiv
        (discreteNerveVertex_comp_discreteDiagram (fun a : A ↦ F.app _ a.1.1) a)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
      rw [edgeFamilyCone_app_discreteNerveVertex, h]
    · refine (isEffectiveEpimorphism_iff_forall_isIso hU hColim φ).2 fun m ⟨k, hk⟩ ↦
        hL m fun y e he ↦ ?_
      obtain ⟨ℓ, -, hℓφ⟩ := hleg ⟨⟨y, e⟩, he⟩
      exact ⟨homMk ℓ ≫ k, by rw [Category.assoc, hk, hℓφ]⟩

/-! ### HTT Proposition 6.2.4.2 -/

/-- The maximal sieve is a canonical covering, in subobject form: the identity of `F c` factors
through every monomorphism in question. -/
private theorem isSubobjectCovering_top {C X : SSet.{v}} [X.Quasicategory]
    (hX : IsCartesianFibration (arrowEndpoint X 1)) (F : C ⟶ X) (c : C _⦋0⦌) :
    IsSubobjectCovering F (⊤ : Sieve (HomotopyCategory.mk c)) := fun m hm ↦ by
  obtain ⟨h, hh⟩ := hm c (SSet.Edge.id c) trivial
  rw [SSet.Edge.map_id] at hh
  exact InfinityMonoOver.isIso_of_id_le hX m ⟨h, hh⟩

/-- Transitivity of canonical coverings, in subobject form. A monomorphism `m` into `F c` through
which `F g` factors for every `g ∈ R` is pulled back along `F h` for `h ∈ S`; the result is an
equivalence because `h^* R` covers, so `F h` factors through `m`, and `m` is an equivalence
because `S` covers. -/
private theorem isSubobjectCovering_of_pullback {C X : SSet.{v}} [C.Quasicategory]
    [X.Quasicategory] (hX : IsCartesianFibration (arrowEndpoint X 1)) (F : C ⟶ X)
    {c : C _⦋0⦌} {S R : Sieve (HomotopyCategory.mk c)} (hS : IsSubobjectCovering F S)
    (hR : ∀ (y : C _⦋0⦌) (g : C.Edge y c), S.arrows (homMk g) →
      IsSubobjectCovering F (R.pullback (homMk g))) :
    IsSubobjectCovering F R := fun m hm ↦ by
  refine hS m fun y g hg ↦ ?_
  have hiso : IsIso (homMk (InfinityMonoOver.pullback hX (g.map F) m).hom) :=
      hR y g hg (InfinityMonoOver.pullback hX (g.map F) m) fun z w hw ↦ by
    refine (InfinityMonoOver.exists_comp_pullback_iff hX (g.map F) m _).2 ?_
    have hcomp := SSet.HomotopyCategory.homMk_comp_homMk (SSet.Edge.compStruct w g)
    obtain ⟨h, hh⟩ := hm z (w.comp g) (by rw [← hcomp]; exact hw)
    exact ⟨h, hh.trans
      (SSet.HomotopyCategory.homMk_comp_homMk ((SSet.Edge.compStruct w g).map F)).symm⟩
  obtain ⟨i, -, hi⟩ := hiso.out
  obtain ⟨k, hk⟩ := (InfinityMonoOver.le_pullback_iff hX (g.map F) m (InfinityMonoOver.id _)).1
    ⟨i, hi.trans (SSet.HomotopyCategory.homMk_id _).symm⟩
  exact ⟨k, hk.trans (by simp [InfinityMonoOver.id])⟩

/-- Stability of canonical coverings under pullback, in subobject form. Let `S` cover `c` and
`g : d → c`. Take a coproduct `∐ F (x a)` of the covering family with its effective epimorphism
`φ` to `F c`, and pull `φ` back along `F g` to `φ' : Q' → F d`, an effective epimorphism by HTT
Remark 6.2.3.8. A monomorphism `m` into `F d` through which `F w` factors for every `w ∈ g^* S`
receives `φ'`: by universality of coproducts this may be checked on the pullbacks of the summands,
which map to `F (d ×_c x a)` because `F` preserves pullbacks, and `d ×_c x a → d` lies in
`g^* S`. So `m` is an equivalence. -/
private theorem isSubobjectCovering_pullback {C X : SSet.{v}} [C.Quasicategory] [X.Quasicategory]
    [FunctorToTypes.Small.{w} C]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {F : C ⟶ X}
    (hF : ∀ σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{v}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{v}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUA : ∀ (A : Type v) [Small.{w} A], HasUniversalColimitsOfShape (nerve (Discrete A)) X)
    (hColimA : ∀ (A : Type v) [Small.{w} A] (d : nerve (Discrete A) ⟶ X),
      ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} {S : Sieve (HomotopyCategory.mk c)} (hS : IsSubobjectCovering F S)
    (ge : C.Edge d c) : IsSubobjectCovering F (S.pullback (homMk ge)) := fun m hm ↦ by
  obtain ⟨A, hA, x, g, hg, ψ, hψ, -, φ, hφ, hℓ⟩ :=
    (isCanonicalCovering_iff_forall_isIso F hU hColim hUA hColimA S).2 hS
  obtain ⟨E, hE⟩ := exists_isMonoPullbackSquare hU.1 (ge.map F) φ
  have hφ' : IsEffectiveEpimorphism (pullbackEdge hE) :=
    hφ.baseChange_of_isCartesianEdge hU hColim hE.1 hE.2.2
      (by rw [pullbackEdge_edge, Equiv.symm_apply_apply])
  refine (isEffectiveEpimorphism_iff_forall_isIso hU hColim _).1 hφ' m ?_
  refine exists_comp_of_forall_pullback_joinConeLeg (hUA A) (hColimA A) hψ
    (pullbackSourceEdge hE) (pullbackEdge hE) m fun k z a b hab ↦ ?_
  obtain ⟨a₀, rfl⟩ := exists_discreteNerveVertex_eq k
  obtain ⟨ℓ, hℓe, hℓφ⟩ := hℓ a₀
  obtain ⟨D, w, u', hsq, hlift⟩ := exists_pullback_lift_map hC hF (g a₀) ge
  have hleg : homMk (joinConeLeg ψ (SSet.yonedaEquiv (discreteNerveVertex A a₀))) =
      eqToHom (congrArg HomotopyCategory.mk (src_eq_of_edge_eq hℓe.symm)) ≫ homMk ℓ := by
    rw [homMk_eq_of_edge_eq hℓe.symm]
    simp
  obtain ⟨χ, hχ⟩ := hlift (a ≫ eqToHom (congrArg HomotopyCategory.mk
    (src_eq_of_edge_eq hℓe.symm))) (b ≫ homMk (pullbackEdge hE)) (by
      simp only [Category.assoc]
      rw [← pullback_square hE, ← reassoc_of% hab, reassoc_of% hleg, hℓφ])
  obtain ⟨n, hn⟩ := hm D w (by
    change S.arrows (homMk w ≫ homMk ge)
    rw [← hsq]
    exact S.downward_closed (hg a₀) _)
  exact ⟨χ ≫ n, by rw [Category.assoc, hn, hχ]⟩

/-- **HTT Proposition 6.2.4.2, on the homotopy category.** In the setting of
`isCanonicalCovering_iff_forall_isIso`, let `C` be an ∞-category with pullbacks and let `F`
carry pullback squares to pullback squares. The canonical coverings relative to `F` form a
Grothendieck topology on `hC`. -/
def canonicalHomotopyGrothendieckTopology {C X : SSet.{v}} [C.Quasicategory] [X.Quasicategory]
    [FunctorToTypes.Small.{w} C]
    (F : C ⟶ X) (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hF : ∀ σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{v}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{v}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUA : ∀ (A : Type v) [Small.{w} A], HasUniversalColimitsOfShape (nerve (Discrete A)) X)
    (hColimA : ∀ (A : Type v) [Small.{w} A] (d : nerve (Discrete A) ⟶ X),
      ∃ c, IsInfinityColimit d c) :
    GrothendieckTopology C.HomotopyCategory where
  sieves x := {S | IsCanonicalCovering.{w} F (c := HomotopyCategory.objEquiv x) S}
  top_mem' x := (isCanonicalCovering_iff_forall_isIso F hU hColim hUA hColimA _).2
    (isSubobjectCovering_top hU.1 F _)
  pullback_stable' x y S f hS := by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    exact (isCanonicalCovering_iff_forall_isIso F hU hColim hUA hColimA _).2
      (isSubobjectCovering_pullback hC hF hU hColim hUA hColimA
        ((isCanonicalCovering_iff_forall_isIso F hU hColim hUA hColimA _).1 hS) e)
  transitive' x S hS R hR :=
    (isCanonicalCovering_iff_forall_isIso F hU hColim hUA hColimA _).2
      (isSubobjectCovering_of_pullback hU.1 F
        ((isCanonicalCovering_iff_forall_isIso F hU hColim hUA hColimA _).1 hS)
        fun _ g hg ↦ (isCanonicalCovering_iff_forall_isIso F hU hColim hUA hColimA _).1 (hR hg))

/-- **HTT Proposition 6.2.4.2.** Let `C` be a `w`-small ∞-category with pullbacks, `X` an
∞-category with universal `N(Δ)ᵒᵖ`-indexed colimits and universal coproducts indexed by `w`-small
sets `A : Type v`, and all colimits of these shapes, and `F : C ⟶ X` a functor carrying pullback
squares to pullback squares. The canonical coverings relative to `F` form a Grothendieck
topology on `C` in the sense of HTT Definition 6.2.2.1: a sieve `S` on `c` covers exactly when
the corresponding sieve `(sieveEquivObjectSieve c).symm S` of `hC` is a canonical covering
(`mem_canonicalInfinityGrothendieckTopology_iff`). This is not Mathlib's
`Sheaf.canonicalTopology`, which is intrinsic to a category; this topology depends on `F`. -/
def canonicalInfinityGrothendieckTopology {C X : SSet.{v}} [C.Quasicategory] [X.Quasicategory]
    [FunctorToTypes.Small.{w} C]
    (F : C ⟶ X) (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hF : ∀ σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{v}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{v}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUA : ∀ (A : Type v) [Small.{w} A], HasUniversalColimitsOfShape (nerve (Discrete A)) X)
    (hColimA : ∀ (A : Type v) [Small.{w} A] (d : nerve (Discrete A) ⟶ X),
      ∃ c, IsInfinityColimit d c) :
    InfinityGrothendieckTopology C :=
  (infinityGrothendieckTopologyEquivHomotopy C).symm
    (canonicalHomotopyGrothendieckTopology F hC hF hU hColim hUA hColimA)

/-- The covering sieves of `canonicalHomotopyGrothendieckTopology` are the canonical coverings. -/
theorem mem_canonicalHomotopyGrothendieckTopology_iff {C X : SSet.{v}} [C.Quasicategory]
    [FunctorToTypes.Small.{w} C] [X.Quasicategory] (F : C ⟶ X)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hF : ∀ σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{v}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{v}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUA : ∀ (A : Type v) [Small.{w} A], HasUniversalColimitsOfShape (nerve (Discrete A)) X)
    (hColimA : ∀ (A : Type v) [Small.{w} A] (d : nerve (Discrete A) ⟶ X),
      ∃ c, IsInfinityColimit d c)
    {c : C _⦋0⦌} (S : Sieve (HomotopyCategory.mk c)) :
    S ∈ canonicalHomotopyGrothendieckTopology F hC hF hU hColim hUA hColimA
        (HomotopyCategory.mk c) ↔ IsCanonicalCovering.{w} F S :=
  Iff.rfl

/-- The covering sieves of `canonicalInfinityGrothendieckTopology` are the canonical coverings. -/
theorem mem_canonicalInfinityGrothendieckTopology_iff {C X : SSet.{v}} [C.Quasicategory]
    [FunctorToTypes.Small.{w} C] [X.Quasicategory] (F : C ⟶ X)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hF : ∀ σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{v}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{v}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUA : ∀ (A : Type v) [Small.{w} A], HasUniversalColimitsOfShape (nerve (Discrete A)) X)
    (hColimA : ∀ (A : Type v) [Small.{w} A] (d : nerve (Discrete A) ⟶ X),
      ∃ c, IsInfinityColimit d c)
    {c : C _⦋0⦌} (S : ObjectSieve c) :
    S ∈ (canonicalInfinityGrothendieckTopology F hC hF hU hColim hUA hColimA).sieves c ↔
      IsCanonicalCovering.{w} F ((sieveEquivObjectSieve c).symm S) :=
  Iff.rfl

/-- Under `infinityGrothendieckTopologyEquivHomotopy`, the canonical topology on `C` corresponds to
the canonical topology on `hC`. -/
theorem infinityGrothendieckTopologyEquivHomotopy_canonicalInfinityGrothendieckTopology
    {C X : SSet.{v}} [C.Quasicategory] [FunctorToTypes.Small.{w} C] [X.Quasicategory]
    (F : C ⟶ X) (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hF : ∀ σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{v}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{v}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUA : ∀ (A : Type v) [Small.{w} A], HasUniversalColimitsOfShape (nerve (Discrete A)) X)
    (hColimA : ∀ (A : Type v) [Small.{w} A] (d : nerve (Discrete A) ⟶ X),
      ∃ c, IsInfinityColimit d c) :
    infinityGrothendieckTopologyEquivHomotopy C
        (canonicalInfinityGrothendieckTopology F hC hF hU hColim hUA hColimA) =
      canonicalHomotopyGrothendieckTopology F hC hF hU hColim hUA hColimA :=
  (infinityGrothendieckTopologyEquivHomotopy C).apply_symm_apply _

/-- A left exact functor (HTT Remark 5.3.2.2) carries pullback squares to pullback squares, so
it satisfies the hypothesis of `canonicalInfinityGrothendieckTopology`. -/
theorem IsLeftExact.isPullbackSquare_comp {C X : SSet.{u}} {F : C ⟶ X} (hF : IsLeftExact F)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hσ : IsPullbackSquare σ) : IsPullbackSquare (σ ≫ F) :=
  (isLeftExactAt_iff_isPullbackSquare F _).1 (hF.isLeftExactAt _) σ hσ rfl

end

end HigherToposTheory
