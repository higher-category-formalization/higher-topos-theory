module

public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.CanonicalTopologyAdjoint
public import HigherToposTheory.Chapter6.LocallySurjectiveSheafMaps
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import all HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies

/-!
# Effective epimorphisms and the canonical topology

Clause (2) of [HTT, Proposition 6.2.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=617)
(April 2017, printed p. 599). Let `C` be a small ∞-category with finite limits, `X` a semitopos and
`F` a functor from presheaves on `C` to `X` with right adjoint `G`. Suppose that the composite
`f : C ⟶ X` of `F` with the Yoneda embedding is left exact, and give `C` the canonical topology
relative to `f`. By clause (1), `G` factors through sheaves. If `f` is fully faithful and generates
`X` under colimits, then `G` carries effective epimorphisms of `X` to effective epimorphisms of
sheaves.

## Main results

- `SiteSheaves.isEffectiveEpimorphism_map_rightAdjoint_factorization`: the clause, for every
  factorization `G'` of `G` through sheaves, and `SiteSheaves.isLocallySurjective_map_rightAdjoint`:
  the hypothesis of HTT Lemma 6.2.4.5 for `G p`.
- `IsInfinityTopos.exists_rightAdjoint_factorization_isEffectiveEpimorphism`: both clauses, for an
  ∞-topos.
- `IsEffectiveEpimorphism.isIso_of_forall_factors`: let `p : y ⟶ z` be an effective epimorphism and
  `m` a monomorphism into `z`. If `k ≫ p` factors through `m` for all `k : a ⟶ y` with `a` in a
  family which generates under colimits, then `m` is an equivalence.
- `InfinityMonoOver.isStableUnderSmallColimits_factors`: the objects all of whose maps to `y` factor
  through a given monomorphism into `y` are stable under small colimits.

## Hypotheses

They are those of `Chapter6/CanonicalTopologyAdjoint`: small colimits exist in `X` (`hColim`) and
are universal (`hUniv`), `C` has pullbacks and `f` preserves them. Moreover `f` is fully faithful
and generates `X` under small colimits. Effectiveness of groupoids and presentability of `X` are not
used.

## Route

Let `p : Y ⟶ Z` be an effective epimorphism and `η : j(c) ⟶ G Z`, with adjoint `η' : f c ⟶ Z`. It
suffices to show that the sieve of all `g : d ⟶ c` for which `f g ≫ η'` lifts along `p` is covering.
So let `m` be a monomorphism into `f c` through which `f g` factors for all these `g`. The base
change `p' : Y' ⟶ f c` of `p` along `η'` is an effective epimorphism. For `k : f d ⟶ Y'` the
composite `k ≫ p'` is `f g` for some `g`, since `f` is full, and `g` is in the sieve. Hence all
these composites factor through `m`, and `m` is an equivalence. HTT uses an effective epimorphism
onto `Y'` from a coproduct of objects `f d` instead of the last step.

Private declarations of the files under `import all` are used for pullback squares and for the
Yoneda embedding on homotopy classes.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Factoring through a monomorphism -/

/-- **Factoring through a monomorphism is stable under colimits.** Let small colimits exist in `X`
and be universal, and let `n` be a monomorphism into `y`. The objects `z` such that every map
`z ⟶ y` factors through `n` are stable under small colimits. -/
theorem InfinityMonoOver.isStableUnderSmallColimits_factors {X : SSet.{v}} [X.Quasicategory]
    (hUniv : HasSmallUniversalColimits.{v, w} X)
    (hColim : ∀ (K : SSet.{v}) [FunctorToTypes.Small.{w} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c) {y : X _⦋0⦌} (n : InfinityMonoOver y) :
    IsStableUnderSmallColimits.{w} (C := X) fun z ↦ ∀ k : z ⟶ HomotopyCategory.mk y,
      ∃ h : z ⟶ HomotopyCategory.mk n.source, h ≫ homMk n.hom = k := by
  refine isStableUnderSmallColimits_iff.2 fun K _ q hq hb k ↦ ?_
  let p : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ X := q
  have hU := hUniv K
  obtain ⟨k, rfl⟩ : ∃ k' : X.Edge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ p)) y,
    homMk k' = k := exists_edge_of_homotopyCategory_hom k
  have h : InfinityMonoOver.id _ ≤ InfinityMonoOver.pullback hU.1 k n := by
    refine InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le hU (fun d ↦ hColim K d) hq
      fun x ↦ ?_
    obtain ⟨h, hh⟩ := hb x (homMk (joinConeLeg p x) ≫ homMk k)
    obtain ⟨χ, hχ⟩ := (InfinityMonoOver.exists_comp_pullback_iff hU.1 k n
      (homMk (joinConeLeg p x))).2 ⟨h, hh⟩
    exact (InfinityMonoOver.le_pullback_iff hU.1 _ _ _).2 ⟨homMk _ ≫ χ, by rw [Category.assoc, hχ]⟩
  obtain ⟨ψ, hψ⟩ := (InfinityMonoOver.le_pullback_iff hU.1 k n _).1 h
  refine ⟨ψ, hψ.trans ?_⟩
  simp [InfinityMonoOver.id]

/-- **An effective epimorphism is tested on a generating family.** Let small colimits exist in `X`
and be universal, let `A` generate `X` under small colimits, and let `p : y ⟶ z` be an effective
epimorphism. If `m` is a monomorphism into `z` such that `k ≫ p` factors through `m` for every
`k : a ⟶ y` with `a` in `A`, then `m` is an equivalence. -/
theorem IsEffectiveEpimorphism.isIso_of_forall_factors {X : SSet.{v}} [X.Quasicategory]
    [FunctorToTypes.Small.{w} (simplexCategoryNerve.{v}).op]
    (hUniv : HasSmallUniversalColimits.{v, w} X)
    (hColim : ∀ (K : SSet.{v}) [FunctorToTypes.Small.{w} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c) {A : Set (X _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{w} A)
    {y z : X _⦋0⦌} {p : X.Edge y z} (hp : IsEffectiveEpimorphism p) (m : InfinityMonoOver z)
    (h : ∀ a ∈ A, ∀ k : HomotopyCategory.mk a ⟶ HomotopyCategory.mk y,
      ∃ l : HomotopyCategory.mk a ⟶ HomotopyCategory.mk m.source,
        l ≫ homMk m.hom = k ≫ homMk p) : IsIso (homMk m.hom) := by
  have hU := hUniv (simplexCategoryNerve.{v}).op
  refine (isEffectiveEpimorphism_iff_forall_isIso hU (fun d ↦ hColim _ d) p).1 hp m ?_
  let n := InfinityMonoOver.pullback hU.1 p m
  have hP := hA _ (fun a ha k ↦ (InfinityMonoOver.exists_comp_pullback_iff hU.1 p m k).2 (h a ha k))
    (n.isStableUnderSmallColimits_factors hUniv hColim)
  have hy : y ∈ (fullSubcategory X fun z ↦ ∀ k : z ⟶ HomotopyCategory.mk y,
      ∃ h : z ⟶ HomotopyCategory.mk n.source, h ≫ homMk n.hom = k).obj (op ⦋0⦌) := by
    rw [hP]; trivial
  obtain ⟨l, hl⟩ := (InfinityMonoOver.exists_comp_pullback_iff hU.1 p m (𝟙 _)).1
    ((mem_fullSubcategory_obj_zero _ _).1 hy (𝟙 _))
  exact ⟨l, hl.trans (Category.id_comp _)⟩

namespace SiteSheaves

variable {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]

variable {F : presheaves C ⟶ X} {G : X ⟶ presheaves C}

/-- **The criterion of HTT Lemma 6.2.4.5 for a right adjoint.** In the situation of HTT Proposition
6.2.4.6(2), the functor `G` carries effective epimorphisms of `X` to locally surjective maps of
presheaves. -/
theorem isLocallySurjective_map_rightAdjoint (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    {Y Z : X _⦋0⦌} {p : X.Edge Y Z} (hp : IsEffectiveEpimorphism p) :
    IsLocallySurjective (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)
      (p.map G) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory := (quasicategory_ulift_iff _).2 ‹_›
  have := small_simplexCategoryNerve_op.{u}
  obtain ⟨A⟩ : Nonempty (mapHomotopyCategory F ⊣ mapHomotopyCategory G) :=
    adj.nonempty_adjunction
  intro c η
  refine ⟨liftingSieve (p.map G) η, ?_, fun d g hg ↦ (liftingSieve_homMk_iff _ _ _).1 hg⟩
  rw [mem_smallCanonicalTopology_iff, OrderIso.symm_apply_apply,
    isCanonicalCovering_liftedSieve_iff _ hUniv hColim]
  intro m hm
  have hU := hUniv (simplexCategoryNerve.{u + 1}).op
  let j := printedYonedaEmbedding C ≫ F
  -- `η` corresponds to a morphism `f c ⟶ Z`.
  let θ : HomotopyCategory.mk (j.app (op ⦋0⦌) (ULift.up c)) ⟶ HomotopyCategory.mk Z :=
    (A.homEquiv (HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex c))
      (HomotopyCategory.mk Z)).symm (homMk η)
  obtain ⟨η', hη'⟩ : ∃ η' : X.Edge (j.app (op ⦋0⦌) (ULift.up c)) Z, homMk η' = θ :=
    exists_edge_of_homotopyCategory_hom θ
  -- The base change of `p` along it.
  obtain ⟨E, hE⟩ := exists_isMonoPullbackSquare hU.1 η' p
  have hp' : IsEffectiveEpimorphism (pullbackEdge hE) :=
    hp.baseChange_of_isCartesianEdge hU (fun d ↦ hColim _ d) hE.1 hE.2.2 (by
      rw [pullbackEdge_edge, Equiv.symm_apply_apply])
  refine hp'.isIso_of_forall_factors hUniv hColim hgen m ?_
  rintro _ ⟨⟨d⟩, rfl⟩ k
  -- Every morphism `f d ⟶ f c` comes from `C`.
  obtain ⟨g, hg⟩ : ∃ g : C.Edge d c, homMk ((uliftEdge g).map j) =
      k ≫ homMk (pullbackEdge hE) := by
    obtain ⟨ff⟩ := hff.ordinary
    let φ : HomotopyCategory.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (ULift.up d) ⟶
        HomotopyCategory.mk (ULift.up c) := ff.preimage (k ≫ homMk (pullbackEdge hE))
    obtain ⟨e, he⟩ : ∃ e : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge (ULift.up d) (ULift.up c),
      homMk e = φ := exists_edge_of_homotopyCategory_hom φ
    refine ⟨loweredEdge e, ?_⟩
    exact (congrArg (mapHomotopyCategory j).map he).trans (ff.map_preimage _)
  -- It belongs to the sieve, since `k` gives a lift of `f g ≫ η'` to `Y`.
  have hS : (liftingSieve (p.map G) η).arrows (homMk g) := by
    let κ : HomotopyCategory.mk (j.app (op ⦋0⦌) (ULift.up d)) ⟶ HomotopyCategory.mk Y :=
      k ≫ homMk (pullbackSourceEdge hE)
    have h₁ : κ ≫ homMk p = homMk ((uliftEdge g).map j) ≫ homMk η' := by
      rw [Category.assoc, pullback_square hE, hg, Category.assoc]
    have h₂ : A.homEquiv (HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex c)) _ θ =
      homMk η := Equiv.apply_symm_apply _ _
    let d' : (presheaves C).HomotopyCategory := HomotopyCategory.mk (printedYonedaVertex d)
    have h₃ := A.homEquiv_naturality_right (X := d') κ (homMk p)
    have h₄ := A.homEquiv_naturality_left (X' := d') (homMk (yonedaEdge g)) θ
    rw [h₂] at h₄
    rw [h₁, hη'] at h₃
    exact (liftingSieve_homMk_iff _ _ _).2 ⟨A.homEquiv d' _ κ, h₃.symm.trans h₄⟩
  obtain ⟨h, hh⟩ := hm d g hS
  exact ⟨h, hh.trans hg⟩

/-- **HTT Proposition 6.2.4.6(2).** Let `C` be a small ∞-category with pullbacks, `X` an ∞-category
in which small colimits exist and are universal, and `F` a functor from presheaves on `C` to `X`
with right adjoint `G`. Suppose that the composite `f` of `F` with the Yoneda embedding preserves
pullbacks, is fully faithful and generates `X` under small colimits. If `G'` is the factorization of
`G` through the sheaves for the canonical topology relative to `f`
(`SiteSheaves.exists_rightAdjoint_factorization`), then `G'` preserves effective epimorphisms. -/
theorem isEffectiveEpimorphism_map_rightAdjoint_factorization
    (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    {G' : X ⟶ (sheavesOnSite (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv
      hColim) : SSet.{u + 1})} (hG' : G' ≫ (sheavesOnSite _).ι = G)
    {Y Z : X _⦋0⦌} {p : X.Edge Y Z} (hp : IsEffectiveEpimorphism p) :
    IsEffectiveEpimorphism (p.map G') := by
  subst hG'
  exact isEffectiveEpimorphism_of_isLocallySurjective _
    (isLocallySurjective_map_rightAdjoint adj hC hf hUniv hColim hff hgen hp)

end SiteSheaves

/-! ### The case of an ∞-topos -/

open SiteSheaves in
/-- **HTT Proposition 6.2.4.6 for an ∞-topos.** Let `F` be a functor from presheaves on a small
∞-category `C` with pullbacks to an ∞-topos, with right adjoint `G`. Suppose that the composite `f`
of `F` with the Yoneda embedding is left exact, fully faithful and generates the ∞-topos under small
colimits. Then `G` factors through a functor `G'` to the sheaves for the canonical topology, and
`G'` carries effective epimorphisms to effective epimorphisms. -/
theorem IsInfinityTopos.exists_rightAdjoint_factorization_isEffectiveEpimorphism {C : SSet.{u}}
    [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {F : presheaves C ⟶ X} {G : X ⟶ presheaves C} (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : IsLeftExact (printedYonedaEmbedding C ≫ F))
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F)) :
    ∃ G' : X ⟶ (sheavesOnSite (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC
      hf.isPullbackSquare_comp hX.smallColimits_universal.1 hX.smallColimits_universal.2) :
        SSet.{u + 1}), G' ≫ (sheavesOnSite _).ι = G ∧
      ∀ ⦃Y Z : X _⦋0⦌⦄ (p : X.Edge Y Z), IsEffectiveEpimorphism p →
        IsEffectiveEpimorphism (p.map G') := by
  obtain ⟨G', hG'⟩ := hX.exists_rightAdjoint_factorization adj hC hf
  exact ⟨G', hG', fun _ _ _ hp ↦ isEffectiveEpimorphism_map_rightAdjoint_factorization adj hC _ _ _
    hff hgen hG' hp⟩

end

end HigherToposTheory
