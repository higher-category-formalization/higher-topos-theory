module

public import HigherToposTheory.Chapter6.NToposCharacterization
public import HigherToposTheory.Chapter6.LeftExactDetection
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
public import HigherToposTheory.Chapter6.PresentableNCategories
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization

/-!
# Locality of truncated morphisms along a categorical equivalence

[HTT Theorem 6.4.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=658)
(April 9, 2017, printed p. 640), implication (2) ⇒ (4). Condition (2) gives an `∞`-topos `𝒴` and
an equivalence `𝒳 → τ≤n−1 𝒴`. HTT Propositions 6.4.4.6 and 6.4.4.7 show that `τ≤n−1 𝒴` itself
satisfies (4) (`htt6415_two_imp_four_truncatedObjects`). This file transports (4) along the
equivalence.

## Main results

* `TruncatedLocalityTransport.isLocalMorphismClass_preimage`: for a categorical equivalence
  `g : 𝒳 → 𝒳'` and a local class `S'` of morphisms of `𝒳'` (Definition 6.1.3.8, in the
  colimit-descent form of Lemma 6.1.3.7), the class of morphisms `f` of `𝒳` with `g ∘ f ∈ S'` is
  local. Categorical equivalences preserve and reflect limit and colimit diagrams
  (`isLimitDiagram_comp_iff_of_categoricalEquivalences`,
  `isColimitDiagram_comp_iff_of_categoricalEquivalences`).
* `TruncatedLocalityTransport.isTruncatedMorphism_map_iff`: if `𝒳` has finite limits, a
  categorical equivalence preserves `k`-truncated morphisms (HTT Proposition 5.5.6.16) and
  reflects them for `k ≥ -2` (`isTruncatedMorphism_of_forall_map`).
* `TruncatedLocalityTransport.isLocalMorphismClass_truncatedEdges_iff`: for an equivalence
  between `n`-topoi, the class of `k`-truncated morphisms is local in one if and only if it is
  local in the other.
* `htt6415_two_imp_four`: **HTT Theorem 6.4.1.5, (2) ⇒ (4)** for an arbitrary categorical
  equivalence `𝒳 → τ≤n−1 𝒴`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u w

namespace HigherToposTheory

namespace TruncatedLocalityTransport

section Transport

variable {X X' : SSet.{u}}

/-- The coherent square of an edge of `Fun(Δ¹, 𝒳)` followed by `g` is the coherent square of its
image in `Fun(Δ¹, 𝒳')`. -/
theorem arrowCoherentSquare_postcomp (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) (g : X ⟶ X') :
    arrowCoherentSquare (F ≫ (ihom Δ[1]).map g) = arrowCoherentSquare F ≫ g := by
  rw [arrowCoherentSquare_eq, arrowCoherentSquare_eq, uncurry_natural_right]
  simp only [Category.assoc]

variable [X.Quasicategory] [X'.Quasicategory] {g : X ⟶ X'}

/-- A categorical equivalence preserves and reflects Cartesian transformations. -/
theorem isCartesianTransformation_postcomp_iff (hg : categoricalEquivalences g) {K : SSet.{u}}
    (d : K ⟶ (ihom Δ[1]).obj X) :
    IsCartesianTransformation (d ≫ (ihom Δ[1]).map g) ↔ IsCartesianTransformation d :=
  forall_congr' fun e ↦ by
    rw [← Category.assoc, arrowCoherentSquare_postcomp]
    exact isLimitDiagram_comp_iff_of_categoricalEquivalences hg _

/-- **Locality along a categorical equivalence.** Let `g : 𝒳 → 𝒳'` be a categorical equivalence
of quasicategories and `S'` a local class of morphisms of `𝒳'` (HTT Definition 6.1.3.8, in the
colimit-descent form of HTT Lemma 6.1.3.7). Then the morphisms `f` of `𝒳` with `g ∘ f ∈ S'` form a
local class. -/
theorem isLocalMorphismClass_preimage (hg : categoricalEquivalences g)
    {S' : Set ((Δ[1] : SSet.{u}) ⟶ X')}
    (hS' : LocalMorphismClasses.IsLocalMorphismClass.{u, w} S') :
    LocalMorphismClasses.IsLocalMorphismClass.{u, w}
      (Set.ofPred fun f : (Δ[1] : SSet.{u}) ⟶ X ↦ f ≫ g ∈ S') := by
  have hv (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
      arrowVertexEquiv X' (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) v) =
        arrowVertexEquiv X v ≫ g :=
    LocalMorphismClasses.arrowVertexEquiv_postcomp g v
  refine ⟨fun F hF h0 ↦ ?_, fun K _ α h0 h1 hK hS ↦ ?_⟩
  · have key (i : Fin 2) :
        arrowVertexEquiv X'
            (SSet.yonedaEquiv (stdSimplex.δ i ≫ F ≫ (ihom (Δ[1] : SSet.{u})).map g)) =
          arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ i ≫ F)) ≫ g := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp, hv]
    have h := hS'.1 (F ≫ (ihom (Δ[1] : SSet.{u})).map g)
      (by
        rw [arrowCoherentSquare_postcomp]
        exact (isLimitDiagram_comp_iff_of_categoricalEquivalences hg _).2 hF)
      (by rw [key]; exact h0)
    rw [key] at h
    exact h
  · let α' := α ≫ (ihom (Δ[1] : SSet.{u})).map g
    have hev (i : Fin 2) : α' ≫ arrowEndpoint X' i = (α ≫ arrowEndpoint X i) ≫ g := by
      simp only [α', Category.assoc, arrowEndpoint_postcomp]
    obtain ⟨hC, hA⟩ := hS'.2 K α'
      ((congrArg IsColimitDiagram (hev 0)).mpr
        ((isColimitDiagram_comp_iff_of_categoricalEquivalences hg _).2 h0))
      ((congrArg IsColimitDiagram (hev 1)).mpr
        ((isColimitDiagram_comp_iff_of_categoricalEquivalences hg _).2 h1))
      (by
        rw [show simplicialRightConeDiagram.app K ≫ α' =
          (simplicialRightConeDiagram.app K ≫ α) ≫ (ihom (Δ[1] : SSet.{u})).map g from
            (Category.assoc _ _ _).symm]
        exact (isCartesianTransformation_postcomp_iff hg _).2 hK)
      (fun k ↦ by
        change arrowVertexEquiv X' (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌)
          ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k)) ∈ S'
        rw [hv]
        exact hS k)
    refine ⟨(isCartesianTransformation_postcomp_iff hg α).1 hC, ?_⟩
    change arrowVertexEquiv X' (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌)
      (α.app (op ⦋0⦌) (simplicialRightConeVertex K))) ∈ S' at hA
    rw [hv] at hA
    exact hA

/-- **Truncated morphisms along a categorical equivalence.** Let `g : 𝒳 → 𝒳'` be a categorical
equivalence and suppose that `𝒳` has finite limits. For `k ≥ -2`, a morphism `f` of `𝒳` is
`k`-truncated if and only if `g(f)` is (HTT Proposition 5.5.6.16 and Lemma 5.5.6.15). -/
theorem isTruncatedMorphism_map_iff (hg : categoricalEquivalences g)
    (hX : AdmitsFiniteColimits X.op) {k : ℤ} (hk : -2 ≤ k) {x y : X _⦋0⦌} (f : Edge x y) :
    IsTruncatedMorphism k (f.map g) ↔ IsTruncatedMorphism k f := by
  have hL : IsLeftExact g :=
    LeftExactInfinityCategories.isLeftExact_of_categoricalEquivalences hg
  refine ⟨fun hf ↦ ?_, fun hf ↦ IsLeftExact.isTruncatedMorphism_map hL
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hX K p) k f hf⟩
  have : (mapHomotopyCategory g).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences g
      hg).isEquivalence_mapHomotopyCategory
  refine isTruncatedMorphism_of_forall_map (ι := PUnit.{1}) (F := fun _ ↦ g)
    (fun p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hX _ p) (fun _ ↦ hL)
    (fun _ _ e he ↦ ?_) hk (fun _ ↦ hf)
  have h := he PUnit.unit
  change IsIso ((mapHomotopyCategory g).map (homMk e)) at h
  exact isIso_of_fully_faithful (mapHomotopyCategory g) (homMk e)

/-- Under the hypotheses of `isTruncatedMorphism_map_iff`, the `k`-truncated morphisms of `𝒳` are
the morphisms `f` with `g ∘ f` a `k`-truncated morphism of `𝒳'`. -/
theorem truncatedEdges_eq_preimage (hg : categoricalEquivalences g)
    (hX : AdmitsFiniteColimits X.op) {k : ℤ} (hk : -2 ≤ k) :
    truncatedEdges X k =
      Set.ofPred (fun f : (Δ[1] : SSet.{u}) ⟶ X ↦ f ≫ g ∈ truncatedEdges X' k) := by
  ext f
  change IsTruncatedMorphism k (Edge.mk' (SSet.yonedaEquiv f)) ↔
    IsTruncatedMorphism k (Edge.mk' (SSet.yonedaEquiv (f ≫ g)))
  rw [← isTruncatedMorphism_map_iff hg hX hk (Edge.mk' (SSet.yonedaEquiv f))]
  exact isTruncatedMorphism_iff_of_edge (by rw [SSet.yonedaEquiv_comp]; rfl)

/-- Let `g : 𝒳 → 𝒳'` be a categorical equivalence, with `𝒳` admitting finite limits. If the
`k`-truncated morphisms of `𝒳'` form a local class, so do those of `𝒳` (`k ≥ -2`). -/
theorem isLocalMorphismClass_truncatedEdges_of_categoricalEquivalences
    (hg : categoricalEquivalences g) (hX : AdmitsFiniteColimits X.op) {k : ℤ} (hk : -2 ≤ k)
    (h : LocalMorphismClasses.IsLocalMorphismClass.{u, w} (truncatedEdges X' k)) :
    LocalMorphismClasses.IsLocalMorphismClass.{u, w} (truncatedEdges X k) := by
  rw [truncatedEdges_eq_preimage hg hX hk]
  exact isLocalMorphismClass_preimage hg h

end Transport

section NTopoi

variable {n : ℕ} {X X' : SSet.{u + 1}}

/-- In an `n`-topos, the root locality predicate `IsLocalMorphismClass` (HTT Definition 6.1.3.8)
is the colimit-descent predicate of HTT Lemma 6.1.3.7. -/
theorem _root_.HigherToposTheory.IsNTopos.isLocalMorphismClass_iff [X.Quasicategory]
    (hX : IsNTopos.{u, u + 1} n X) (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)) :
    IsLocalMorphismClass.{u + 1, u} S ↔ LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S :=
  LocalMorphismClasses.rootIsLocalMorphismClass_iff_isLocalMorphismClass
    (arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hX.hasSmallUniversalColimits)
    hX.isPresentableQuasicategory.2 hX.hasSmallUniversalColimits S

/-- Let `e : 𝒳 → 𝒳'` be a categorical equivalence between `n`-topoi. For `k ≥ -2`, the class of
`k`-truncated morphisms of `𝒳` is local (HTT Definition 6.1.3.8) if and only if that of `𝒳'`
is. -/
theorem isLocalMorphismClass_truncatedEdges_iff [X.Quasicategory] [X'.Quasicategory]
    (hX : IsNTopos.{u, u + 1} n X) (hX' : IsNTopos.{u, u + 1} n X') {e : X ⟶ X'}
    (he : categoricalEquivalences e) {k : ℤ} (hk : -2 ≤ k) :
    IsLocalMorphismClass.{u + 1, u} (truncatedEdges X k) ↔
      IsLocalMorphismClass.{u + 1, u} (truncatedEdges X' k) := by
  rw [hX.isLocalMorphismClass_iff, hX'.isLocalMorphismClass_iff]
  obtain ⟨e', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have he' := (categoricalEquivalences_iff_exists_inverse e').2 ⟨e, h₂, h₁⟩
  exact ⟨isLocalMorphismClass_truncatedEdges_of_categoricalEquivalences he'
      hX'.admitsFiniteColimits_op hk,
    isLocalMorphismClass_truncatedEdges_of_categoricalEquivalences he
      hX.admitsFiniteColimits_op hk⟩

end NTopoi

end TruncatedLocalityTransport

open TruncatedLocalityTransport in
/-- **HTT Theorem 6.4.1.5, (2) ⇒ (4).** Let `𝒴` be an `∞`-topos, `n : ℕ` and
`e : 𝒳 → τ≤n−1 𝒴` a categorical equivalence. Then small colimits in `𝒳` are universal, `𝒳` is
equivalent to an `n`-category, and the class of `(n − 2)`-truncated morphisms of `𝒳` is local
(HTT Definition 6.1.3.8). -/
theorem htt6415_two_imp_four {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ)
    {e : X ⟶ (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1})} (he : categoricalEquivalences e) :
    HasSmallUniversalColimits.{u + 1, u} X ∧
      (∃ (D : SSet.{u + 1}) (f : D ⟶ X),
        IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
      IsLocalMorphismClass.{u + 1, u} (truncatedArrows X n) := by
  let : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hX : IsNTopos.{u, u + 1} n X := hY.isNTopos_of_equivalence he
  refine ⟨hX.hasSmallUniversalColimits, hX.exists_isNCategory, ?_⟩
  have hEq : truncatedArrows X n = truncatedEdges X ((n : ℤ) - 2) :=
    Set.ext fun f ↦ mem_truncatedArrows_coe n f
  rw [hEq, isLocalMorphismClass_truncatedEdges_iff hX (hY.isNTopos_truncatedObjects n) he
    (by omega)]
  exact TruncatedLocalClasses.proposition_6_4_4_7_nTopos_isLocalMorphismClass hY n

end HigherToposTheory
