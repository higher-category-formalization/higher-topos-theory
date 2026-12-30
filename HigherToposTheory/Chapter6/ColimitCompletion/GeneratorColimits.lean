module

public import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
public import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import HigherToposTheory.Chapter4.SmallSubcomplexIndex
import all HigherToposTheory.Chapter5.ColimitPreservationOnCompacts

/-!
# Colimit preservation tested on `κ`-small diagrams of generators

The form of HTT Proposition 5.5.1.9 used in the proof of HTT Lemma 6.3.4.2
([HTT](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628), April 9, 2017, printed p. 610).
There `X ≃ Ind_κ(D)` and Fun^L(X, E) ≃ Fun⁰(D, E) is deduced from HTT Propositions 5.3.5.10 and
5.5.1.9. The printed statement of 5.5.1.9 tests the restriction of a functor to all `κ`-compact
objects of `X`. For `κ = ω` the category `D` need not be idempotent complete, so its objects need
not exhaust the `κ`-compact objects of `X`. For `κ > ω`, `D` admits `κ`-small colimits, hence
colimits of idempotents, so it is idempotent complete (HTT Corollary 4.4.5.15) and `D ≃ X^κ`
(HTT Lemma 5.4.2.4). The generator form below avoids the idempotent-completion step for every `κ`.

`preservesSmallColimits_of_generators` tests colimit preservation only on `κ`-small diagrams
which factor through a given fully faithful functor `g : A → C` from a small ∞-category whose
values are `κ`-compact and generate `C` under small `κ`-filtered colimits. The proof is the proof
of `preservesSmallColimits_iff_isSmallKappaContinuous_and_kappaCompactObjects` (`ColimitPreservationOnCompacts`),
whose private lemmas are reused: a small-colimit preserving functor `R` from presheaves on `A`
to `C` extending `g` restricts to an equivalence from a full subcategory of presheaves, and
`R ≫ f` is a left Kan extension of its restriction to the representables because a small diagram
of generators is the union of its `κ`-small subdiagrams. Only these subdiagrams have to be
tested, and they factor through `g` up to homotopy.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits IsKappaSmall)
open scoped Simplicial

universe u w s

namespace HigherToposTheory.ColimitCompletion

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Let `C` have small colimits, and let `g : A → C` be a fully faithful functor from a small
∞-category whose values are `κ`-compact and generate `C` under small `κ`-filtered colimits. A
functor `f : C ⟶ D` preserving small `κ`-filtered colimits preserves small colimits as soon as,
for each `κ`-small diagram `p` in `A`, some cone on `p` is carried by `g` and by `g ≫ f` to colimit
diagrams. -/
theorem preservesSmallColimits_of_generators {A : SSet.{u}} [A.Quasicategory]
    {C D : SSet.{max (u + 1) w}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsSmallColimits.{u} C) {κ : Cardinal.{s}} (hκ : κ.IsRegular)
    (g : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ C)
    (hg : SimplicialMap.IsFullyFaithful g)
    (hgc : ∀ a, IsKappaCompactObject.{max (u + 1) w, s, u} κ (g.app (op ⦋0⦌) a))
    (hgen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{max (u + 1) w}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ)
      (d : K ⟶ PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A))
      (c : simplicialRightCone K ⟶ C),
      AreHomotopic (simplicialRightConeDiagram.app K ≫ c) (d ≫ g) ∧ IsColimitDiagram c ∧
        Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅ HomotopyCategory.mk x))
    {f : C ⟶ D}
    (hf : ∀ {J : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} J], IsKappaFiltered J κ →
      ∀ c : simplicialRightCone J ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ f))
    (hsmall : ∀ {K : SSet.{max (u + 1) w}}, IsKappaSmall K κ →
      ∀ p : K ⟶ PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A),
        ∃ c : simplicialRightCone K ⟶
            PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A),
          simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram (c ≫ g) ∧
            IsColimitDiagram (c ≫ g ≫ f)) :
    PreservesSmallColimits.{u} f := by
  have := quasicategory_lifted.{u, w} A
  -- A presentation of `C` by presheaves on `A`.
  obtain ⟨R, hR', hRg⟩ := (isFreeCocompletion_yoneda.{u, w} A).exists_extension
    (D := C) (fun {K} hK d ↦ @hC K hK d) (g := g) (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  have hR : PreservesSmallColimits.{u} R := fun {K} hK ↦ hR' hK
  have hff : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, w} A ≫ R) :=
    isFullyFaithful_of_areHomotopic hRg.symm hg
  have hRc (a) : IsKappaCompactObject.{max (u + 1) w, s, u} κ
      ((PresheafAmbient.yoneda.{u, w} A ≫ R).app (op ⦋0⦌) a) := by
    obtain ⟨i⟩ := hRg.nonempty_iso_app a
    exact (hgc _).of_iso i.symm
  let P := mappingEquivalenceObjects R
  have hE : categoricalEquivalences ((fullSubcategory _ P).ι ≫ R) := by
    refine categoricalEquivalences_of_isFullyFaithful
      (isFullyFaithful_mappingEquivalenceObjects @hR) ⟨fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨K, _, hK, d, c, hbase, hc, ⟨i⟩⟩ := hgen x
    obtain ⟨q, hq, hqc⟩ := admitsSmallColimits_presheaves.{u, w} A
      (d ≫ PresheafAmbient.yoneda.{u, w} A)
    let z : (fullSubcategory _ P : SSet.{max (u + 1) w}) _⦋0⦌ := ⟨colimitConeApex q,
      (mem_fullSubcategory_obj_zero _ _).2
        (mappingEquivalenceObjects_colimitConeApex @hR hff hRc hK _ q hqc hq)⟩
    have h : AreHomotopic (q ≫ R) c := areHomotopic_cones_of_base (hR q hqc) hc (by
      rw [← Category.assoc, hq, Category.assoc]
      exact (hRg.comp_left d).trans hbase.symm)
    obtain ⟨j⟩ := h.nonempty_iso_app (simplicialRightConeVertex K)
    exact ⟨HomotopyCategory.mk z, ⟨j ≪≫ i⟩⟩
  -- Colimits of small diagrams of generators are preserved.
  have hdiag {K : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A))
      (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
      (hbase : simplicialRightConeDiagram.app K ≫ c = p ≫ PresheafAmbient.yoneda.{u, w} A ≫ R) :
      IsColimitDiagram (c ≫ f) := by
    refine isColimitDiagram_comp_of_smallSubcomplexes hκ @hf c hc fun V ↦ ?_
    have : FunctorToTypes.Small.{u} V.val.toSSet := fun d ↦
      small_of_injective (f := (Subtype.val : V.val.obj d → K.obj d)) Subtype.val_injective
    obtain ⟨q, hq, hqc⟩ := hC (V.val.ι ≫ simplicialRightConeDiagram.app K ≫ c)
    obtain ⟨b, hb, hbg, hbgf⟩ := hsmall V.property (V.val.ι ≫ p)
    have h : AreHomotopic q (b ≫ g) := areHomotopic_cones_of_base hqc hbg (by
      rw [hq, hbase, ← Category.assoc _ b g, hb, Category.assoc]
      simpa only [Category.assoc] using hRg.comp_left (V.val.ι ≫ p))
    refine ⟨q, hq, hqc, (isColimitDiagram_iff_of_areHomotopic (h.comp_right f)).2 ?_⟩
    rw [Category.assoc]
    exact hbgf
  -- Hence `R ≫ f` is a left Kan extension of its restriction to the representable presheaves.
  have hRf : PreservesSmallColimits.{u} (R ≫ f) := by
    apply PresheafAmbient.preservesSmallColimits_of_isPointwiseLeftKan A
    intro X
    have := PresheafAmbient.densityIndex_small.{u, w} A X
    have h := hdiag (K := PresheafAmbient.densityIndex.{u, w} A X)
      (PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u, w} A)
      (SSet.const (X := Δ[0]) X)) (PresheafAmbient.densityCone.{u, w} A X ≫ R)
      (@hR _ this _ (PresheafAmbient.isColimitDiagram_densityCone A X)) (by
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ R) (PointwiseKanExtension.linkEvaluation_inl ..))
    let i := (PresheafAmbient.representables.{u, w} A).ι
    change IsColimitDiagram (PointwiseKanExtension.linkEvaluation i
      (SSet.yonedaEquiv.symm X) ≫ R ≫ f)
    rw [SSet.yonedaEquiv_symm_zero]
    apply (isColimitDiagram_restrict_iff (isCofinal_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _
        (PresheafAmbient.categoricalEquivalences_densityToRepresentables A X))) _).2
    change IsColimitDiagram (simplicialRightConeFunctor.map
      (PresheafAmbient.densityToRepresentables A X) ≫
        PointwiseKanExtension.linkEvaluation (PresheafAmbient.representables A).ι
          (SSet.const X) ≫ R ≫ f)
    rw [← Category.assoc, PresheafAmbient.densityToRepresentables_evaluation, ← Category.assoc]
    exact h
  -- Every small diagram in `C` lifts to presheaves up to homotopy.
  intro K hK c hc
  have : (fullSubcategory _ P : SSet.{max (u + 1) w}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨g', -, hg'⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hE
  let p := simplicialRightConeDiagram.app K ≫ c
  obtain ⟨q, hq, hqc⟩ := admitsSmallColimits_presheaves.{u, w} A (K := K)
    (p ≫ g' ≫ (fullSubcategory _ P).ι)
  have h : AreHomotopic (q ≫ R) c := areHomotopic_cones_of_base (hR q hqc) hc (by
    have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg').comp_left p
    rw [Category.comp_id] at h
    rw [← Category.assoc, hq]
    simpa only [Category.assoc] using h)
  refine (isColimitDiagram_iff_of_areHomotopic (h.comp_right f)).1 ?_
  rw [Category.assoc]
  exact hRf q hqc

end

end HigherToposTheory.ColimitCompletion
