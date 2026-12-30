module

public import HigherToposTheory.Chapter6.NToposCoverByValues
public import HigherToposTheory.Chapter6.NToposKernelPairTruncation
public import HigherToposTheory.Chapter6.NToposValueTruncation
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import all HigherToposTheory.Chapter5.FullyFaithfulPresheafFunctors
import all HigherToposTheory.Chapter6.AccessiblePresheafLocalizations

/-!
# Truncated canonical sheaves lie in the essential image of `G` (HTT Proposition 6.4.3.6)

[HTT Proposition 6.4.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=664) (April 9, 2017,
printed pp. 646–648). In the second half of the printed proof, `F : P(C) → X` is left adjoint to a
fully faithful `G`, `F ∘ j` is the inclusion of `C`, and every `(n - 1)`-truncated sheaf for the
canonical topology is shown to lie in the essential image `X₀` of `G` by induction on the truncation
degree. The induction `SiteSheaves.essentialImageProperty_of_isTruncatedObject` (in
`HigherToposTheory.Chapter6.NToposCechInduction`) takes four inputs as hypotheses besides those of
the setting: `heff`, `hGtrunc`, `hcover` and `hker`. This file assembles the discharges of the
sibling modules and adds the one for representables.

## Main results

* `SiteSheaves.nonempty_iso_rightAdjoint_printedYonedaVertex`: for `F ⊣ G` with `F ∘ j` fully
  faithful, the representable `j(d)` is equivalent to `G(F(j(d)))` in the homotopy category of
  `P(C)`. Printed: "`X₀` contains the essential image of the Yoneda embedding" (p. 648). This is
  the input `hrep` of `SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_coproduct`.
* `SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct`:
  every `(n - 1)`-truncated canonical sheaf lies in the essential image of `G`, under the hypotheses
  of the setting (those of 6.2.4.6 with `G` fully faithful and `X` with finite limits), hypothesis
  (iv) of the printed proposition (`hiv`: a groupoid object of `X` is effective exactly when it is
  `n`-efficient), and `hGcoprod`.

The four inputs of the induction are discharged as follows:

* `hker` by `SiteSheaves.exists_isTruncatedMorphism_cechNerve_degree_one` (base change of the
  relative diagonal, HTT Lemma 5.5.6.15);
* `heff` and `hGtrunc` by `hiv`, through HTT Proposition 6.4.3.4
  (`isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid`);
* `hcover` by `SiteSheaves.exists_isEffectiveEpimorphism_of_coproduct`, from `hrep`, which is proved
  here, and `hGcoprod`.

## The representables

The unit `j(d) → G(F(j(d)))` is an equivalence. `F` preserves small colimits, being a left adjoint
(HTT Proposition 5.2.3.5). `F` induces equivalences `Map(j(a), j(d)) → Map(F j(a), F j(d))`, because
`F ∘ j` and `j` are fully faithful. Every presheaf is a small colimit of representables, so `F`
induces equivalences `Map(Y, j(d)) → Map(F Y, F j(d))` for every `Y`, and the unit at `j(d)` is an
isomorphism by the Yoneda lemma in the homotopy category. These steps are the private lemmas
`geometric_on_yoneda_vertices` (`Chapter5/FullyFaithfulPresheafFunctors`) and
`isIso_unit_of_mappingEquivalenceObjects` (`Chapter6/AccessiblePresheafLocalizations`) on main,
applied after moving `P(C)` to the ambient universe of `PresheafAmbient`. No Yoneda detection of
equivalences on mapping spaces is needed.

## Boundary

The input `hGcoprod` stays a hypothesis: for every small coproduct diagram `q` of `X`, maps from the
`G(q_i)` to an `(n - 1)`-truncated canonical sheaf extend over `G` of the apex (existence part of
"`X₀` is stable under small coproducts in `Shv≤n−1(C)`", printed p. 647). The printed argument uses
disjoint coproducts in `X` (Lemma 6.1.5.1), universality of colimits, `G(∅)` initial and Lemma
6.2.4.4 (`SiteSheaves.isLimitDiagram_of_isCoproductDiagram_comp`). It is discharged in
`HigherToposTheory.Chapter6.NToposCoproductStability`
(`SiteSheaves.exists_comp_eq_of_isCoproductDiagram`) under hypothesis (iii) of the printed
proposition, disjoint coproducts in `X`, which is not among the hypotheses here. That module also
states the assembled theorem with `hGcoprod` replaced by (iii).
The theorem also assumes both halves of (iv), as the printed proposition does.
Not stated here: the first half of the printed proof (minimality of `X`, the choice of `κ` with Lemma
6.4.3.5, the construction of `C`, `F` and `G`), and the identification of `X` with `Shv≤n−1(C)` for a
small `n`-category `C`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace SiteSheaves

variable {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
  {F : presheaves C ⟶ X} {G : X ⟶ presheaves C}

/-- The presheaves of `NToposCechInduction` and the presheaves in the ambient universe of
`PresheafAmbient`. -/
private def ambientIso (C : SSet.{u}) :
    printedPresheaves C ≅ PresheafAmbient.presheaves.{u, u + 1} C :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)

/-- **Representables lie in the essential image of `G` (HTT Proposition 6.4.3.6, p. 648).** Let
`F : P(C) → X` be left adjoint to `G`, with `F ∘ j` fully faithful. Then the unit
`j(d) → G(F(j(d)))` is an equivalence. This is the input `hrep` of
`essentialImageProperty_of_isTruncatedObject_of_coproduct`, with `x = F(j(d))`. -/
theorem nonempty_iso_rightAdjoint_printedYonedaVertex (adj : IsQuasicategoryLeftAdjoint F G)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F)) (d : C _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex d) ≅
      HomotopyCategory.mk (G.app (op ⦋0⦌) (F.app (op ⦋0⦌) (printedYonedaVertex d)))) := by
  let e := ambientIso C
  have : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let R : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X := e.inv ≫ F
  let G' : X ⟶ PresheafAmbient.presheaves.{u, u + 1} C := G ≫ e.hom
  have he : IsQuasicategoryLeftAdjoint e.inv e.hom := isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (e.inv_hom_id ▸ .refl _) (e.hom_inv_id ▸ .refl _)
  have hadj : IsQuasicategoryLeftAdjoint R G' := isQuasicategoryLeftAdjoint_comp _ _ _ _ he adj
  have hR : PresheafAmbient.PreservesSmallColimits.{u} R := fun q hq ↦ hadj.isColimitDiagram_comp q hq
  have hiso {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] (i : A ≅ B) :
      SimplicialMap.IsFullyFaithful i.hom :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso i.hom)).1
  let eL : PresheafAmbient.ambientLift.{u, u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj C :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (fun _ ↦ rfl)
  have hfac : PresheafAmbient.yoneda.{u, u + 1} C ≫ R = eL.hom ≫ printedYonedaEmbedding C ≫ F := by
    rfl
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  have : (PresheafAmbient.ambientLift.{u, u + 1}.obj
      ((SSet.uliftFunctor.{u + 1, u}).obj C)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hff' : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, u + 1} C ≫ R) := by
    rw [hfac]
    exact (hiso eL).comp hff
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation R G').1 hadj
  have hY := isIso_unit_of_mappingEquivalenceObjects hR η hη (ULift.up (printedYonedaVertex d))
    (fun a ↦ geometric_on_yoneda_vertices C R hff' a d)
  let φ := homMk (SliceClassification.homEdge η (ULift.up (printedYonedaVertex d)))
  have : IsIso φ := hY
  exact ⟨@asIso _ _ _ _ ((mapHomotopyCategory e.inv).map φ) (Functor.map_isIso _ φ)⟩

/-- **HTT Proposition 6.4.3.6: truncated canonical sheaves lie in the essential image of `G`.** In
the setting of `essentialImageProperty_of_isTruncatedObject`, assume hypothesis (iv) of the printed
proposition (`hiv`: a groupoid object of `X` is effective exactly when it is `n`-efficient) and
`hGcoprod` (maps from the `G`-images of the summands of a small coproduct of `X` to an
`(n - 1)`-truncated canonical sheaf extend over the `G`-image of the coproduct). Then every
`(n - 1)`-truncated sheaf for the canonical topology lies in the essential image of `G`.

The inputs `hker`, `heff`, `hGtrunc` and `hcover` of the induction are discharged by
`exists_isTruncatedMorphism_cechNerve_degree_one`, by `hiv` with
`isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid`, and by
`exists_isEffectiveEpimorphism_of_coproduct` with `nonempty_iso_rightAdjoint_printedYonedaVertex`. -/
theorem essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct
    (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    (hGff : SimplicialMap.IsFullyFaithful G) (hX : AdmitsFiniteColimits X.op) {n : ℕ}
    (hiv : ∀ Q : SimplicialObjectIn X, IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid n Q)
    (hGcoprod : ∀ {I : Type (u + 1)} [Small.{u} I]
      (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ⟶ X), IsCoproductDiagram q →
      ∀ A : (presheaves C) _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) A →
      A ∈ (sheavesOnSite
        (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌) →
      ∀ φ : ∀ i : I, HomotopyCategory.mk (X := presheaves C)
          (G.app (op ⦋0⦌) ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i))) ⟶
            HomotopyCategory.mk A,
      ∃ χ : HomotopyCategory.mk (X := presheaves C) (G.app (op ⦋0⦌) (colimitConeApex q)) ⟶
          HomotopyCategory.mk A,
        ∀ i, homMk ((colimitConeLeg q (discreteVertex i)).map G) ≫ χ = φ i)
    {A : (presheaves C) _⦋0⦌} (hA : IsTruncatedObject ((n : ℤ) - 1) A)
    (hAsh : A ∈ (sheavesOnSite
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌)) :
    essentialImageProperty G (HomotopyCategory.mk A) :=
  essentialImageProperty_of_isTruncatedObject_of_coproduct adj hC hf hUniv hColim hff hgen hGff hX
    (fun Q hQ ↦ (hiv Q).2 hQ)
    (isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid adj fun Q hQ ↦ (hiv Q).1 hQ)
    (fun d ↦ ⟨_, nonempty_iso_rightAdjoint_printedYonedaVertex adj hff d⟩) hGcoprod
    (fun hk _ _ _ f hf p V hV ↦
      exists_isTruncatedMorphism_cechNerve_degree_one adj hGff hX hk f hf p V hV) hA hAsh

end SiteSheaves

end

end HigherToposTheory
