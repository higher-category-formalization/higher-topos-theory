module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
public import HigherToposTheory.Chapter6.GeometricMorphismComposition

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FunctorFactorizationSystem
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter7.HomotopyDimension
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter5.FunctorFactorizationSystem
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.SpacesConnectiveTruncatedFactorization

/-!
# The connective-truncated factorization in an ∞-topos

Let `X` be an ∞-topos and let `n ≥ -2`. Every morphism `f` of `X` is the composition of an
`(n + 1)`-connective morphism and an `n`-truncated morphism
(`IsInfinityTopos.exists_connective_truncated_factorization`). In HTT this is the `n`-truncation of
`f` as an object of the slice over its target, together with
[HTT Proposition 6.5.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679). So the two
classes of morphisms form a factorization system
(`IsInfinityTopos.isFactorizationSystem_connective_truncated`). This is
[HTT Example 5.2.8.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=391).

## Proof

We do not use presentability or the existence of truncations.

* For spaces, the factorization is a relative coskeleton
  (`exists_connective_truncated_factorization_spaces`).
* By [HTT Corollary 5.2.8.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=392) a
  factorization system on spaces gives one on `Fun(K, 𝒮)`, whose classes are defined pointwise. The
  evaluation functors are left exact, and they detect effective epimorphisms and equivalences. So
  the pointwise classes are the `(n + 1)`-connective and the `n`-truncated morphisms.
* For a left exact localization `L ⊣ R` of `Fun(K, 𝒮)`, we apply `L` to the factorization of `R f`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Functor categories -/

section FunctorCategory

variable {K : SSet.{u + 1}} [((ihom K).obj spaces.{u}).Quasicategory]

omit [((ihom K).obj spaces.{u}).Quasicategory] in
private theorem yonedaEquiv_symm_edge_map_evalAtVertex {a b : ((ihom K).obj spaces.{u}) _⦋0⦌}
    (e : Edge a b) (v : K _⦋0⦌) : SSet.yonedaEquiv.symm (e.map (evalAtVertex v spaces.{u})).edge =
      SSet.yonedaEquiv.symm e.edge ≫
        LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation K spaces.{u} v := by
  change _ = _ ≫ evalAtVertex v spaces.{u}
  rw [SSet.yonedaEquiv_symm_comp, Edge.map_edge]

omit [((ihom K).obj spaces.{u}).Quasicategory] in
/-- Connective morphisms of `Fun(K, 𝒮)` are detected pointwise. -/
private theorem isNConnective_of_mem_pointwiseEdgeClass
    (hD : ConnectivityAmbient ((ihom K).obj spaces.{u})) {n : ℤ}
    {x y : ((ihom K).obj spaces.{u}) _⦋0⦌} {g : Edge x y}
    (hg : SSet.yonedaEquiv.symm g.edge ∈
      pointwiseEdgeClass K (connectiveEdges spaces.{u} (connectivityDegreeOfInt n))) :
    IsNConnective (connectivityDegreeOfInt n) g := by
  have hS := connectivityAmbient_spaces.{u}
  let := hS.quasicategory
  obtain hn' | hn' := lt_or_ge n 0
  · rw [connectivityDegreeOfInt_of_neg hn']
    exact isNConnective_bot g
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
  rw [connectivityDegreeOfInt_natCast] at hg ⊢
  refine hD.isNConnective_of_forall_map hS (F := fun v ↦ evalAtVertex v spaces.{u})
    (fun v ↦ presheaves.isLeftExact_value K v)
    (fun _ _ f h ↦ isEffectiveEpimorphism_functorSpaces_of_forall f h) m fun v ↦ ?_
  have h := hg v
  rwa [← yonedaEquiv_symm_edge_map_evalAtVertex,
    yonedaEquiv_symm_edge_mem_connectiveEdges_iff] at h

/-- Truncated morphisms of `Fun(K, 𝒮)` are detected pointwise. -/
private theorem isTruncatedMorphism_of_mem_pointwiseEdgeClass {n : ℤ} (hn : -2 ≤ n)
    [(spaces.{u}).Quasicategory] {x y : ((ihom K).obj spaces.{u}) _⦋0⦌} {p : Edge x y}
    (hp : SSet.yonedaEquiv.symm p.edge ∈ pointwiseEdgeClass K (truncatedEdges spaces.{u} n)) :
    IsTruncatedMorphism n p := by
  refine isTruncatedMorphism_of_forall_map (F := fun v ↦ evalAtVertex v spaces.{u})
    (fun q ↦ presheaves.finiteLimits_functorSpace K inferInstance q)
    (fun v ↦ presheaves.isLeftExact_value K v) (fun _ _ f h ↦ ?_) hn fun v ↦ ?_
  · have h' := (isEquivalenceEdge_iff_evalVertex (SSet.yonedaEquiv.symm f.edge)).2 fun v ↦ by
      rw [← yonedaEquiv_symm_edge_map_evalAtVertex]
      exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm (h v)
    exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _) h'
  · have h := hp v
    rwa [← yonedaEquiv_symm_edge_map_evalAtVertex,
      yonedaEquiv_symm_edge_mem_truncatedEdges_iff] at h

/-- The factorization in `Fun(K, 𝒮)`. -/
private theorem exists_factorization_functorSpaces
    (hD : ConnectivityAmbient ((ihom K).obj spaces.{u})) {n : ℤ} (hn : -2 ≤ n)
    {x y : ((ihom K).obj spaces.{u}) _⦋0⦌} (f : Edge x y) :
    ∃ (z : ((ihom K).obj spaces.{u}) _⦋0⦌) (g : Edge x z) (p : Edge z y),
      homMk g ≫ homMk p = homMk f ∧ IsNConnective (connectivityDegreeOfInt (n + 1)) g ∧
        IsTruncatedMorphism n p := by
  have hS := connectivityAmbient_spaces.{u}
  let := hS.quasicategory
  have F := (hS.isFactorizationSystem_of_exists hn fun _ _ f ↦
    exists_connective_truncated_factorization_spaces hn f).pointwise K
  obtain ⟨z, g, p, hgp, hg, hp⟩ := F.exists_homMk_comp_eq f
  exact ⟨z, g, p, hgp, isNConnective_of_mem_pointwiseEdgeClass hD hg,
    isTruncatedMorphism_of_mem_pointwiseEdgeClass hn hp⟩

end FunctorCategory

/-! ### Left exact localizations -/

/-- For a localization `L ⊣ R` the counit `L (R a) ⟶ a` is an equivalence, natural in `a`. -/
private theorem exists_iso_of_isFullyFaithful {D X : SSet.{u}} [D.Quasicategory] [X.Quasicategory]
    {L : D ⟶ X} {R : X ⟶ D} (hAdj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) :
    ∃ i : ∀ a : X _⦋0⦌, HomotopyCategory.mk (L.app _ (R.app _ a)) ≅ HomotopyCategory.mk a,
      ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y),
        homMk ((f.map R).map L) ≫ (i y).hom = (i x).hom ≫ homMk f := by
  obtain ⟨adj⟩ := hAdj.nonempty_adjunction
  obtain ⟨ff⟩ := hR.ordinary
  let := ff.full
  let := ff.faithful
  exact ⟨fun a ↦ @asIso _ _ _ _ (adj.counit.app (HomotopyCategory.mk a))
      (show IsIso (adj.counit.app (HomotopyCategory.mk a)) from inferInstance),
    fun _ _ f ↦ adj.counit.naturality (homMk f)⟩

/-- The factorization in a left exact localization of `Fun(K, 𝒮)`. -/
private theorem exists_factorization_of_localization {K X : SSet.{u + 1}} [X.Quasicategory]
    (hD : ConnectivityAmbient ((ihom K).obj spaces.{u})) (hX : ConnectivityAmbient X)
    {L : (ihom K).obj spaces.{u} ⟶ X} {R : X ⟶ (ihom K).obj spaces.{u}}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) {n : ℤ} (hn : -2 ≤ n) {x y : X _⦋0⦌} (f : Edge x y) :
    ∃ (z : X _⦋0⦌) (g : Edge x z) (p : Edge z y), homMk g ≫ homMk p = homMk f ∧
      IsNConnective (connectivityDegreeOfInt (n + 1)) g ∧
        IsTruncatedMorphism n p := by
  let := hD.quasicategory
  obtain ⟨z, g, p, hgp, hg, hp⟩ := exists_factorization_functorSpaces hD hn (f.map R)
  -- The localization of `R f` is equivalent to `f`.
  obtain ⟨i, hi⟩ := exists_iso_of_isFullyFaithful hAdj hR
  have hgpL : homMk (g.map L) ≫ homMk (p.map L) = homMk ((f.map R).map L) :=
    ((mapHomotopyCategory L).map_comp _ _).symm.trans (congrArg (mapHomotopyCategory L).map hgp)
  obtain ⟨g', hg'⟩ : ∃ g' : Edge x (L.app _ z), homMk g' = (i x).inv ≫ homMk (g.map L) :=
    exists_edge_of_homotopyCategory_hom ((i x).inv ≫ homMk (g.map L))
  obtain ⟨p', hp'⟩ : ∃ p' : Edge (L.app _ z) y, homMk p' = homMk (p.map L) ≫ (i y).hom :=
    exists_edge_of_homotopyCategory_hom (homMk (p.map L) ≫ (i y).hom)
  obtain ⟨c, hc⟩ : ∃ c : Edge (L.app _ (R.app _ y)) y, homMk c = (i y).hom :=
    exists_edge_of_homotopyCategory_hom (i y).hom
  refine ⟨_, g', p', ?_, ?_, ?_⟩
  · rw [hg', hp', Category.assoc, reassoc_of% hgpL, hi f, Iso.inv_hom_id_assoc]
  · refine (isNConnective_iff_of_commSq (f := g.map L) (i x) (Iso.refl _) ?_ _).1 ?_
    · rw [hg', Iso.hom_inv_id_assoc]
      exact Category.comp_id _
    · obtain hn' | hn' := lt_or_ge (n + 1) 0
      · rw [connectivityDegreeOfInt_of_neg hn']
        exact isNConnective_bot _
      obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 1 = m := ⟨(n + 1).toNat, by omega⟩
      rw [hm, connectivityDegreeOfInt_natCast] at hg ⊢
      exact hD.isNConnective_map_of_isLeftExact hX hL
        (fun _ _ _ h ↦ hAdj.isEffectiveEpimorphism_map hL h) m hg
  · refine (isTruncatedMorphism_iff_of_homMk_comp_eq (f := p.map L) (g := c)
      (by rw [hc, hp']) ?_).1 (hL.isTruncatedMorphism_map
        (fun _ hJ q ↦ presheaves.finiteLimits_functorSpace K hJ q) n p hp)
    refine ((isTruncatedMorphism_neg_two_iff_isIso c).2 ?_).mono hn
    rw [hc]
    exact (i y).isIso_hom

/-- **The connective-truncated factorization.** For `n ≥ -2`, every morphism of an ∞-topos is the
composition of an `(n + 1)`-connective morphism `g` and an `n`-truncated morphism `p`. This is the
combination of [HTT Proposition 5.5.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=515)
in the slice over the target with
[HTT Proposition 6.5.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679). -/
theorem IsInfinityTopos.exists_connective_truncated_factorization {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ} (hn : -2 ≤ n) {x y : X _⦋0⦌}
    (f : Edge x y) : ∃ (z : X _⦋0⦌) (g : Edge x z) (p : Edge z y), homMk g ≫ homMk p = homMk f ∧
      IsNConnective (connectivityDegreeOfInt (n + 1)) g ∧ IsTruncatedMorphism n p := by
  have hX' := hX.connectivityAmbient
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  have hD : ConnectivityAmbient (printedPresheaves C) :=
    (isInfinityTopos_of_presheavesIso (Iso.refl (presheaves C))).connectivityAmbient
  let := hD.quasicategory
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  exact exists_factorization_of_localization hD hX' (L := e.inv ≫ L) (R := R ≫ e.hom)
    (hAdj.of_endpointIso e.symm (Iso.refl X) (by simp) (by simp))
    (hR.comp ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1)
    ((isLeftExact_iso_hom e.symm).comp hL) hn f

/-- **HTT Example 5.2.8.16.** For `n ≥ -2`, the `(n + 1)`-connective morphisms and
the `n`-truncated morphisms of an ∞-topos form a factorization system. -/
theorem IsInfinityTopos.isFactorizationSystem_connective_truncated {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ} (hn : -2 ≤ n) :
    IsFactorizationSystem (connectiveEdges X (connectivityDegreeOfInt (n + 1)))
      (truncatedEdges X n) :=
  hX.connectivityAmbient.isFactorizationSystem_of_exists hn fun _ _ f ↦
    hX.exists_connective_truncated_factorization hn f

end

end HigherToposTheory
