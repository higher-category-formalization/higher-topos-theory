module

public import HigherToposTheory.Chapter6.NToposCanonicalSetting
public import HigherToposTheory.Chapter6.NToposCoproductStability
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter5.StrictDiagramFullyFaithful
import HigherToposTheory.Chapter5.TruncatedPresheaves
import HigherToposTheory.Chapter6.StronglySaturatedPreimageSmallGeneration

/-!
# HTT Proposition 6.4.3.6

[HTT Proposition 6.4.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=664) (April 9, 2017,
printed pp. 646–648). Let `X` be an ∞-category such that:

* (i) `X` is presentable;
* (ii) colimits in `X` are universal;
* (iii) coproducts in `X` are disjoint;
* (iv) the effective groupoid objects of `X` are exactly the `n`-efficient groupoid objects.

Then there are a small `n`-category `C` with finite limits, a Grothendieck topology on `C`, and an
equivalence `X → Shv≤n−1(C)`. The source states the proposition for `0 < n < ∞`. Here `n` is any
natural number.

## Main results

* `SiteSheaves.exists_canonicalSetting_of_hasDisjointCoproducts`: from (i)–(iv), a small
  `n`-category `C` with finite limits and an adjunction `F ⊣ G`, `G : X → P(C)` fully faithful, such
  that the essential image of `G` is exactly the `(n - 1)`-truncated sheaves for the canonical
  topology on `C` (printed p. 647: "the essential image of `G` is precisely `Shv≤n−1(C)`").
* `SiteSheaves.exists_categoricalEquivalences_truncatedSheaves_canonicalTopology`: the corestriction
  `X → Shv≤n−1(C)` of `G` is a categorical equivalence, and `G(∅)` is initial in `Shv≤n−1(C)`.
* `SiteSheaves.exists_categoricalEquivalences_truncatedSheaves`: **HTT Proposition 6.4.3.6** as
  printed. The target `Shv≤n−1(C)` is `truncatedObjects (n - 1) (sheavesOnSite J)`, the full
  subcategory of `(n - 1)`-truncated objects of the ∞-category of sheaves. The equivalence is a
  categorical equivalence of simplicial sets, as in `ZeroToposDisjointCoproducts` for `n = 0`
  (Remark 6.4.3.7).

Intermediate results:

* `SiteSheaves.printedYonedaVertex_mem_sheavesOnSite`: in the setting of Proposition 6.2.4.6, the
  representable presheaves are sheaves for the canonical topology.
* `SiteSheaves.isTruncatedObject_sheavesOnSite_iff`: if the representable presheaves are sheaves,
  a sheaf is `k`-truncated in `Shv(C)` if and only if it is `k`-truncated in `P(C)`.

## The proof

The first half of the printed proof is
`SiteSheaves.exists_canonicalSetting_of_isPresentable_of_isTruncatedObject`. Hypothesis (iv) makes
every object of `X` `(n - 1)`-truncated (Proposition 6.4.3.4), so the small model of the
`κ`-compact objects is equivalent to an `n`-category (Proposition 2.3.4.18), and this `n`-category
serves as `C`. The values of `G` are `(n - 1)`-truncated canonical sheaves (Propositions 6.4.3.4 and
6.2.4.6). The second half, every `(n - 1)`-truncated canonical sheaf lies in the essential image of
`G`, is
`SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_hasDisjointCoproducts`,
which uses (iii). A fully faithful functor which is essentially surjective onto
`Shv≤n−1(C)` is a categorical equivalence (`categoricalEquivalences_of_isFullyFaithful`).

## Boundary

Minimality of `X` is not needed. The printed claim that `G(∅)` is initial in `Shv≤n−1(C)` is part
of `SiteSheaves.exists_categoricalEquivalences_truncatedSheaves_canonicalTopology`; it follows from
the equivalence and is not used in the proof (the coproduct step of `NToposCoproductStability` uses
Lemma 6.1.5.1 directly).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace SiteSheaves

section Truncation

variable {C : SSet.{u}} [C.Quasicategory]

/-- If the representable presheaves are sheaves, a sheaf is `k`-truncated as an object of
`Shv(C)` if and only if it is `k`-truncated as an object of `P(C)`, that is, if and only if its
values are `k`-truncated spaces. -/
theorem isTruncatedObject_sheavesOnSite_iff (J : InfinityGrothendieckTopology C)
    (hrep : ∀ d : C _⦋0⦌, printedYonedaVertex d ∈ (sheavesOnSite J).obj (op ⦋0⦌))
    (A : (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌) (k : ℤ) :
    IsTruncatedObject k A ↔ IsTruncatedObject k A.val :=
  (isTruncatedObject_fullSubcategory_printedPresheaves_iff
    (fun d ↦ (mem_sheavesOnSite_iff J _).1 (hrep d)) A k).trans
      (isTruncatedObject_printedPresheaves_iff A.val k).symm

end Truncation

section Setting

variable {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
  {F : presheaves C ⟶ X} {G : X ⟶ presheaves C}

/-- In the setting of HTT Proposition 6.2.4.6, the representable presheaves are sheaves for the
canonical topology: `j(d)` is equivalent to `G(F(j(d)))`, a value of `G`. -/
theorem printedYonedaVertex_mem_sheavesOnSite (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F)) (d : C _⦋0⦌) :
    printedYonedaVertex d ∈ (sheavesOnSite
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌) := by
  obtain ⟨φ⟩ := nonempty_iso_rightAdjoint_printedYonedaVertex adj hff d
  exact (mem_sheavesOnSite_iff _ _).2 (isLocal_of_iso φ.symm ((mem_sheavesOnSite_iff _ _).1
    (rightAdjoint_mem_sheavesOnSite adj hC hf hUniv hColim _)))

end Setting

/-- **HTT Proposition 6.4.3.6, the essential image of `G`.** Let `X` be a presentable ∞-category in
which small colimits are universal and coproducts are disjoint, and in which the effective groupoid
objects are exactly the `n`-efficient ones. Then there are a small `n`-category `C` with finite
limits and `F : P(C) → X` left adjoint to a fully faithful `G`, with `f = F ∘ j` fully faithful,
left exact and generating `X` under small colimits, such that the essential image of `G` consists
exactly of the `(n - 1)`-truncated sheaves for the canonical topology of `f` (printed p. 647). -/
theorem exists_canonicalSetting_of_hasDisjointCoproducts {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) {n : ℕ}
    (hiv : ∀ Q : SimplicialObjectIn X, IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid n Q) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (F : presheaves C ⟶ X) (G : X ⟶ presheaves C)
      (hC : IsCartesianFibration (arrowEndpoint C 1))
      (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
        IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
      (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
        ∃ v, IsInfinityColimit d v),
      IsNCategory (n : ℤ) C ∧ AdmitsFiniteColimits C.op ∧
      IsQuasicategoryLeftAdjoint F G ∧ SimplicialMap.IsFullyFaithful G ∧
      IsLeftExact (printedYonedaEmbedding C ≫ F) ∧
      SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F) ∧
      MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F) ∧
      AdmitsFiniteColimits X.op ∧
      ∀ A : (presheaves C) _⦋0⦌, essentialImageProperty G (HomotopyCategory.mk A) ↔
        A ∈ (sheavesOnSite (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv
          hColim)).obj (op ⦋0⦌) ∧ IsTruncatedObject ((n : ℤ) - 1) A := by
  have htr := isTruncatedObject_of_forall_isNEfficientGroupoid fun Q hQ ↦ (hiv Q).1 hQ
  obtain ⟨-, C, _, F, G, hN, hCfin, -, -, -, -, -, adj, hG, hC, hfl, hff, hgen, hColim, hX⟩ :=
    exists_canonicalSetting_of_isPresentable_of_isTruncatedObject hPres hUniv htr
  have hf := hfl.isPullbackSquare_comp
  refine ⟨C, inferInstance, F, G, hC, hf, hColim, hN, hCfin, adj, hG, hfl, hff, hgen, hX,
    fun A ↦ ⟨?_, fun ⟨hAsh, hA⟩ ↦ ?_⟩⟩
  · rintro ⟨x, ⟨φ⟩⟩
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    replace φ : HomotopyCategory.mk (G.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk A := φ
    exact ⟨(mem_sheavesOnSite_iff _ _).2 (isLocal_of_iso φ ((mem_sheavesOnSite_iff _ _).1
        (rightAdjoint_mem_sheavesOnSite adj hC hf hUniv hColim x))),
      (isTruncatedObject_iff_of_iso φ _).1
        (isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid adj
          (fun Q hQ ↦ (hiv Q).1 hQ) x)⟩
  · exact essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_hasDisjointCoproducts
      adj hC hf hUniv hColim hff hgen hG hX hDis hiv hA hAsh

/-- **HTT Proposition 6.4.3.6, with the canonical topology.** Under hypotheses (i)–(iv), there are
a small `n`-category `C` with finite limits and `F : P(C) → X` left adjoint to a fully faithful
`G`, such that `G` corestricts to a categorical equivalence `X → Shv≤n−1(C)` onto the
`(n - 1)`-truncated objects of the ∞-category of sheaves for the canonical topology of `F ∘ j`.
Moreover `X` has an initial object `∅`, and `G(∅)` is initial in `Shv≤n−1(C)` (printed p. 647). -/
theorem exists_categoricalEquivalences_truncatedSheaves_canonicalTopology {X : SSet.{u + 1}}
    [X.Quasicategory] (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) {n : ℕ}
    (hiv : ∀ Q : SimplicialObjectIn X, IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid n Q) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (F : presheaves C ⟶ X) (G : X ⟶ presheaves C)
      (hC : IsCartesianFibration (arrowEndpoint C 1))
      (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
        IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
      (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
        ∃ v, IsInfinityColimit d v),
      IsNCategory (n : ℤ) C ∧ AdmitsFiniteColimits C.op ∧
      IsQuasicategoryLeftAdjoint F G ∧ SimplicialMap.IsFullyFaithful G ∧
      ∃ g : X ⟶ (truncatedObjects ((n : ℤ) - 1) (sheavesOnSite (smallCanonicalTopology
          (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim) : SSet.{u + 1}) : SSet.{u + 1}),
        g ≫ (truncatedObjects _ _).ι ≫ (sheavesOnSite _).ι = G ∧ categoricalEquivalences g ∧
        HasInitialObject X ∧ ∀ e : X _⦋0⦌, IsInitial X e → IsInitial _ (g.app (op ⦋0⦌) e) := by
  obtain ⟨C, _, F, G, hC, hf, hColim, hN, hCfin, adj, hG, -, hff, -, -, hess⟩ :=
    exists_canonicalSetting_of_hasDisjointCoproducts hPres hUniv hDis hiv
  let J := smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim
  let S := sheavesOnSite J
  let T := truncatedObjects ((n : ℤ) - 1) (S : SSet.{u + 1})
  have : (S : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : (T : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hrep := printedYonedaVertex_mem_sheavesOnSite adj hC hf hUniv hColim hff
  have hGS (x : X _⦋0⦌) := ((hess _).1 ⟨HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩)
  -- The corestriction of `G`.
  let g₀ : X ⟶ (S : SSet.{u + 1}) := Subcomplex.lift G
    (range_le_fullSubcategory_of_vertices _ G fun x ↦ (mem_sheavesOnSite_iff J _).1 (hGS x).1)
  let g : X ⟶ (T : SSet.{u + 1}) := Subcomplex.lift g₀
    (range_le_fullSubcategory_of_vertices _ g₀ fun x ↦
      (isTruncatedObject_sheavesOnSite_iff J hrep (g₀.app (op ⦋0⦌) x) _).2 (hGS x).2)
  have hgι : g ≫ T.ι ≫ S.ι = G := by
    simp only [g, Subcomplex.lift_ι_assoc]
    exact Subcomplex.lift_ι _ _
  have hι : SimplicialMap.IsFullyFaithful (T.ι ≫ S.ι) :=
    (isFullyFaithful_fullSubcategory_ι _).comp (isFullyFaithful_fullSubcategory_ι _)
  have hgff : SimplicialMap.IsFullyFaithful g :=
    StrictDiagram.isFullyFaithful_of_comp (h := 𝟙 _) (hgι ▸ hG) (by simpa using hι)
  suffices hg : categoricalEquivalences g from ⟨C, inferInstance, F, G, hC, hf, hColim, hN, hCfin,
    adj, hG, g, hgι, hg, hasInitialObject_of_admitsSmallColimits hPres.2,
    fun e he ↦ (ZeroToposDisjointCoproducts.isInitial_iff_of_categoricalEquivalences hg e).1 he⟩
  refine categoricalEquivalences_of_isFullyFaithful hgff ⟨fun t ↦ ?_⟩
  -- Essential surjectivity: every `(n - 1)`-truncated sheaf is a value of `G`.
  obtain ⟨t, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective t
  have htS : t.val.val ∈ S.obj (op ⦋0⦌) := t.val.property
  have htT : IsTruncatedObject ((n : ℤ) - 1) t.val :=
    (mem_fullSubcategory_obj_zero _ _).1 t.property
  obtain ⟨x, ⟨φ⟩⟩ := (hess t.val.val).2
    ⟨htS, (isTruncatedObject_sheavesOnSite_iff J hrep t.val _).1 htT⟩
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨hfull⟩ := hι.ordinary
  exact ⟨HomotopyCategory.mk x, ⟨hfull.preimageIso φ⟩⟩

/-- **HTT Proposition 6.4.3.6** (printed pp. 646–648). Let `X` be an ∞-category such that (i) `X`
is presentable, (ii) small colimits in `X` are universal, (iii) coproducts in `X` are disjoint, and
(iv) the effective groupoid objects of `X` are precisely the `n`-efficient groupoid objects. Then
there exist a small `n`-category `C` which admits finite limits, a Grothendieck topology `J` on `C`,
and an equivalence `X → Shv≤n−1(C)`. -/
theorem exists_categoricalEquivalences_truncatedSheaves {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) {n : ℕ}
    (hiv : ∀ Q : SimplicialObjectIn X, IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid n Q) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory (n : ℤ) C ∧ AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C)
        (g : X ⟶ (truncatedObjects ((n : ℤ) - 1) (sheavesOnSite J : SSet.{u + 1}) :
          SSet.{u + 1})),
        categoricalEquivalences g := by
  obtain ⟨C, _, F, -, hC, hf, hColim, hN, hCfin, -, -, g, -, hg, -⟩ :=
    exists_categoricalEquivalences_truncatedSheaves_canonicalTopology hPres hUniv hDis hiv
  exact ⟨C, inferInstance, hN, hCfin, _, g, hg⟩

end SiteSheaves

end

end HigherToposTheory
