module

public import HigherToposTheory.Chapter6.LeftExactPresheafLocalizations
public import HigherToposTheory.Chapter6.OrdinarySheafCardinalFilteredColimits
public import HigherToposTheory.Chapter6.TopologicalCotopologicalFactorization
public import HigherToposTheory.Chapter7.HypercompletionExistence

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LeftAdjointUniqueness
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.LeftExactLocalizations
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.NonTopologicalLocalizations
import HigherToposTheory.Chapter6.SheafPushforwardCriterion
import all HigherToposTheory.Chapter6.HypercompletionLocalization
import all HigherToposTheory.Chapter6.InfinityToposSmallSetLocalization
import all HigherToposTheory.Chapter6.LeftExactPresheafLocalizations
import all HigherToposTheory.Chapter6.TopologicalCotopologicalFactorization
import all HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Automatic accessibility of set-valued and hypercomplete space-valued presheaf localizations

This module completes [HTT Remark 6.1.0.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547)
(April 9, 2017, printed p. 529):

1. **Set-valued presheaf localizations (automatic functor accessibility):**
   Every left exact localization `L ⊣ R` of `C₀ᵒᵖ ⥤ Type w` on a `w`-small category `C₀` (with no
   accessibility assumption) has an automatically accessible right adjoint `R`
   (`isAccessible_rightAdjoint_of_isLeftExactPresheafLocalization`) and an automatically accessible
   localization endofunctor `L ⋙ R`
   (`isAccessible_localizationEndofunctor_of_isLeftExactPresheafLocalization`), complementing
   `isLocallyPresentable_of_isLeftExactPresheafLocalization`.
2. **Hypercomplete `S`-valued presheaf localizations (HTT Remark 6.1.0.5, citing Toën–Vezzosi [80]):**
   Let `X` be an ∞-topos (in particular `X = P(C)` for a small ∞-category `C`) and let
   `L : X ⟶ Y` be a left exact localization (with fully faithful right adjoint `R : Y ⟶ X`, and
   **no accessibility assumption**). If `Y` is hypercomplete (`hypercompletion Y = ⊤`), then:
   - for a replete full subcategory `P`, `L` is automatically an accessible left exact localization
     (`isAccessibleLeftExactLocalization_of_hypercompletion_eq_top`) and its restricted subcategory
     inside the topological part `X' = fullSubcategory X (topologicalPart L)` is literally the
     hypercompletion of `X'` (`restrictObjectProperty_eq_hypercompleteObjects_topologicalPart`);
   - for any localization `(L, R)`, the endofunctor `L ≫ R` is automatically `κ`-continuous for
     some small regular cardinal `κ`, and `Y` is an ∞-topos
     (`exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercompletion_eq_top`);
   - specializing to `X = PresheafAmbient.presheaves C` and `X = presheaves C` gives the exact
     presheaf statement of HTT Remark 6.1.0.5
     (`exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_presheaves`,
     `exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_printedPresheaves`).

## Proof sketch for the hypercomplete case

Without assuming accessibility of `L : X ⟶ fullSubcategory X P`, the class `S` of monomorphisms
inverted by `L` is still pullback-stable because `L` is left exact. Hence
`Q := topologicalPart L = localObjectsFor S` already defines an accessible topological localization
`X' := fullSubcategory X Q` of `X`, which is an ∞-topos. Since `P ≤ Q`, the localization restricts
to a left exact reflector `L₂ : X' ⟶ X''` (`X'' ≅ fullSubcategory X P`) which reflects isomorphisms
on monomorphisms. By HTT Proposition 6.5.2.16 (`IsInfinityTopos.reflectsIsoOnMonomorphisms_iff`),
every arrow inverted by `L₂` is `∞`-connective in `X'`, giving `hypercompleteObjects X' ≤ P|_Q`.
Conversely, `X''` is a left exact localization of presheaves and therefore satisfies
`ConnectivityAmbient` (without accessibility), so `L₂` preserves `∞`-connective morphisms; since
`X''` is hypercomplete, `L₂` inverts all `∞`-connective morphisms of `X'`, giving
`P|_Q ≤ hypercompleteObjects X'`. Thus `P|_Q = hypercompleteObjects X'`, which is an accessible
left exact localization of `X'` by HTT Proposition 6.5.2.8 (`Chapter7.HypercompletionExistence`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.LocalEquivalences
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe w v u

namespace HigherToposTheory

noncomputable section

/-! ### Part 1: Set-valued presheaf localizations (HTT Remark 6.1.0.5, first assertion) -/

section SetValued

/-- **HTT Remark 6.1.0.5 (set-valued presheaves, right adjoint accessibility).** Every left exact
localization `L ⊣ R` of `C₀ᵒᵖ ⥤ Type w` on a `w`-small category `C₀` has an automatically
accessible right adjoint `R` (with no accessibility assumption). -/
theorem isAccessible_rightAdjoint_of_isLeftExactPresheafLocalization
    {C₀ : Type w} [SmallCategory C₀] {C : Type u} [Category.{v} C]
    {L : (C₀ᵒᵖ ⥤ Type w) ⥤ C} {R : C ⥤ (C₀ᵒᵖ ⥤ Type w)}
    (adj : L ⊣ R) [R.Full] [R.Faithful] [PreservesFiniteLimits L] :
    Functor.IsAccessible.{w} R := by
  let J := localizationTopology adj
  let e : C ≌ Sheaf J (Type w) := localizationEquivalenceSheaf adj
  have hcomp : e.functor ⋙ sheafToPresheaf J (Type w) = R := rfl
  have hSheafAcc : Functor.IsAccessible.{w} (sheafToPresheaf J (Type w)) :=
    OrdinarySheafCardinalFilteredColimits.isAccessible_sheafToPresheaf_small.{w} J
  obtain ⟨κ, hReg, hκ⟩ := hSheafAcc
  have : Fact κ.IsRegular := hReg
  have : (sheafToPresheaf J (Type w)).IsCardinalAccessible κ := hκ
  have : e.functor.IsCardinalAccessible κ :=
    { preservesColimitOfShape := fun _ _ _ ↦ inferInstance }
  have : (e.functor ⋙ sheafToPresheaf J (Type w)).IsCardinalAccessible κ := inferInstance
  rw [hcomp] at this
  exact Functor.isAccessible_of_isCardinalAccessible R κ

/-- **HTT Remark 6.1.0.5 (set-valued presheaves, localization endofunctor accessibility).** Every
left exact localization `L ⊣ R` of `C₀ᵒᵖ ⥤ Type w` on a `w`-small category `C₀` has an
automatically accessible localization endofunctor `L ⋙ R` (with no accessibility assumption). -/
theorem isAccessible_localizationEndofunctor_of_isLeftExactPresheafLocalization
    {C₀ : Type w} [SmallCategory C₀] {C : Type u} [Category.{v} C]
    {L : (C₀ᵒᵖ ⥤ Type w) ⥤ C} {R : C ⥤ (C₀ᵒᵖ ⥤ Type w)}
    (adj : L ⊣ R) [R.Full] [R.Faithful] [PreservesFiniteLimits L] :
    Functor.IsAccessible.{w} (L ⋙ R) := by
  have : L.IsLeftAdjoint := ⟨R, ⟨adj⟩⟩
  obtain ⟨κ, hReg, hκ⟩ := isAccessible_rightAdjoint_of_isLeftExactPresheafLocalization adj
  have : Fact κ.IsRegular := hReg
  have : R.IsCardinalAccessible κ := hκ
  have : L.IsCardinalAccessible κ :=
    { preservesColimitOfShape := fun _ _ _ ↦ inferInstance }
  have : (L ⋙ R).IsCardinalAccessible κ := inferInstance
  exact Functor.isAccessible_of_isCardinalAccessible (L ⋙ R) κ

end SetValued

/-! ### Part 2: Hypercomplete space-valued localizations (HTT Remark 6.1.0.5, citing [80]) -/

section HypercompleteSpaceValued

/-- The hypercomplete objects of a quasicategory are closed under isomorphism in the homotopy
category. -/
instance isClosedUnderIsomorphisms_hypercompleteObjects (C : SSet.{u + 1}) [C.Quasicategory] :
    (hypercompleteObjects C).IsClosedUnderIsomorphisms :=
  ⟨fun i hz f hf ↦ Sees.of_iso (hz f hf) i⟩

/-- Any left exact localization of an ∞-topos satisfies `ConnectivityAmbient`, with no
accessibility assumption on the localization. -/
private theorem connectivityAmbient_of_leftExactLocalization {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ Y} {R : Y ⟶ X} (hAdj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) (hLex : IsLeftExact L) :
    ConnectivityAmbient Y := by
  obtain ⟨C, hC, L₀, R₀, hAdj₀, hR₀, hLex₀, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : C.op.Quasicategory := quasicategory_op
  let : K.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C.op).2 inferInstance
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj₀; exact M.sourceQuasicategory
  change PresheafAmbient.presheaves.{u, u + 1} C ≅ D at e
  have he : IsLeftExact e.inv := isLeftExact_of_isIso e.inv
  have hAdjComp : IsQuasicategoryLeftAdjoint (L₀ ≫ L) (R ≫ R₀) :=
    isQuasicategoryLeftAdjoint_comp L₀ L R₀ R hAdj₀ hAdj
  have hRComp : SimplicialMap.IsFullyFaithful (R ≫ R₀) := hR.comp hR₀
  refine connectivityAmbient_of_localization (K := K) (L := e.inv ≫ L₀ ≫ L)
    (R := (R ≫ R₀) ≫ e.hom)
    (hAdjComp.of_endpointIso e.symm (Iso.refl Y) (by simp) (by simp)) ?_ (he.comp (hLex₀.comp hLex))
  exact hRComp.comp ((SimplicialFunctor.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1

private theorem exists_homotopyInverse {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : SSet.categoricalEquivalences e) :
    ∃ s : B ⟶ A, AreHomotopic (e ≫ s) (𝟙 A) ∧ AreHomotopic (s ≫ e) (𝟙 B) := by
  obtain ⟨s, hs₁, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₂⟩

private theorem categoricalEquivalences_of_homotopyInverse {A B : SSet.{u + 1}}
    [A.Quasicategory] [B.Quasicategory] {e : A ⟶ B} {s : B ⟶ A}
    (hs₁ : AreHomotopic (e ≫ s) (𝟙 A)) (hs₂ : AreHomotopic (s ≫ e) (𝟙 B)) :
    SSet.categoricalEquivalences s :=
  (categoricalEquivalences_iff_exists_inverse s).2
    ⟨e, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₂,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₁⟩

/-- A categorical equivalence between quasicategories with `ConnectivityAmbient` transfers
hypercompleteness (`hypercompletion = ⊤`). -/
private theorem hypercompletion_eq_top_of_categoricalEquivalence {A B : SSet.{u + 1}}
    [A.Quasicategory] [B.Quasicategory] (hA : ConnectivityAmbient A) (hB : ConnectivityAmbient B)
    {e : A ⟶ B} (he : SSet.categoricalEquivalences e) (hHypB : hypercompletion B = ⊤) :
    hypercompletion A = ⊤ := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse he
  have hAdj : IsQuasicategoryLeftAdjoint e s := isQuasicategoryLeftAdjoint_of_areHomotopic_id hs₁ hs₂
  have hLex : IsLeftExact e := by
    let : A.op.Quasicategory := quasicategory_op
    let : B.op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op e _).2
      (isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
        ((SSet.categoricalEquivalences_op_iff e).2 he))
  have hCat : SimplicialMap.IsCategoricalEquivalence e :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences e).2 he
  obtain ⟨hff⟩ := ((SimplicialMap.isGeometricEquivalence_iff e).1 hCat).1.ordinary
  have : (SSet.mapHomotopyCategory e).Full := hff.full
  have : (SSet.mapHomotopyCategory e).Faithful := hff.faithful
  refine hypercompletion_eq_top_iff.2 fun f hf ↦ ?_
  let edgeF : Edge _ _ := Edge.mk' (SSet.yonedaEquiv f)
  have hmap : IsNConnective ⊤ (edgeF.map e) := isNConnective_top_map hA hB hAdj hLex hf
  have hiso : IsIso (homMk (edgeF.map e)) :=
    isIso_homMk_of_hypercompletion_eq_top hHypB hmap
  have hiso' : IsIso ((SSet.mapHomotopyCategory e).map (homMk edgeF)) := by
    rwa [SSet.mapHomotopyCategory_map_homMk]
  have : IsIso (homMk edgeF) := isIso_of_fully_faithful (SSet.mapHomotopyCategory e) (homMk edgeF)
  exact this

/-- A left exact reflector onto a replete full subcategory `P` of an ∞-topos `X` restricts to a
left exact reflector onto `P|_Q` inside `Q := topologicalPart L`, which reflects isomorphisms on
monomorphisms — with **no accessibility assumption** on `L`. -/
private theorem restrict_topologicalPart_leftExact_and_reflectsIso
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {P : ObjectProperty X.HomotopyCategory}
    {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) (hLex : IsLeftExact L) :
    let Q := topologicalPart L
    letI : (fullSubcategory X Q : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory Q
    letI : (fullSubcategory (fullSubcategory X Q : SSet.{u + 1})
      (restrictObjectProperty P Q) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    P ≤ Q ∧
      ∃ (L₁ : X ⟶ (fullSubcategory X Q : SSet.{u + 1}))
        (L₂ : (fullSubcategory X Q : SSet.{u + 1}) ⟶
          (fullSubcategory (fullSubcategory X Q : SSet.{u + 1})
            (restrictObjectProperty P Q) : SSet.{u + 1})),
        IsAccessibleLeftExactLocalization Q L₁ ∧
        IsTopologicalLocalization.{u + 1, u} L₁ ∧
        IsQuasicategoryLeftAdjoint L₂
          (fullSubcategory (fullSubcategory X Q : SSet.{u + 1}) (restrictObjectProperty P Q)).ι ∧
        IsLeftExact L₂ ∧
        ReflectsIsoOnMonomorphisms L₂ := by
  let Q := topologicalPart L
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let : (fullSubcategory X Q : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory Q
  let : (fullSubcategory (fullSubcategory X Q : SSet.{u + 1})
    (restrictObjectProperty P Q) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hle : P ≤ Q := le_topologicalPart hAdj
  obtain ⟨L₁, -, hL₁, htop⟩ := hX.exists_topologicalLocalization_localObjectsFor
    Set.inter_subset_right (hLex.isPullbackStable_invertedMonomorphisms hX)
  have hQ : IsInfinityTopos.{u, u + 1} (fullSubcategory X Q : SSet.{u + 1}) :=
    hL₁.isInfinityTopos hX
  obtain ⟨L₂, hL₂⟩ := IsReflectiveSubcategory.restrictObjectProperty ⟨L, hAdj⟩ hle
  have hL₂_lex : IsLeftExact L₂ := by
    refine (isLeftExact_iff_isPullbackStable_invertedArrows L₂
      (fun K _ p ↦ hQ.exists_isInfinityLimit K p)
      (isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ hL₂)).2 ?_
    refine (isPullbackStable_invertedArrows_iff L₂).2 fun σ hσ hσ₁ ↦ ?_
    have hσ' : IsPullbackSquare (σ ≫ (fullSubcategory X Q).ι) :=
      (congrArg IsLimitDiagram (Category.assoc _ _ _)).mp (hL₁.adjunction.isLimitDiagram_comp _ hσ)
    have hst := (isPullbackStable_invertedArrows_iff L).1
      (hLex.isPullbackStable_invertedArrows fun K _ p ↦ hX.exists_isInfinityLimit K p)
    exact (mem_invertedArrows_restrict_iff hle hAdj hL₂ _).2
      (hst (σ ≫ (fullSubcategory X Q).ι) hσ'
        ((mem_invertedArrows_restrict_iff hle hAdj hL₂ _).1 hσ₁))
  have hrefl : ReflectsIsoOnMonomorphisms L₂ := by
    refine reflectsIsoOnMonomorphisms_iff_invertedMonomorphisms.2 fun f hf ↦
      (isEquivalenceEdge_iff_forall_sees f).2 fun z ↦ (sees_ι_iff z f).1 ?_
    exact (mem_fullSubcategory_obj_zero Q _).1 z.property _
      ⟨(mem_invertedArrows_restrict_iff hle hAdj hL₂ f).1 hf.1,
        comp_ι_mem_monomorphismArrows hL₁ hX hf.2⟩
  exact ⟨hle, L₁, L₂, hL₁, htop, hL₂, hL₂_lex, hrefl⟩

/-- **Identification with the hypercompletion of the topological part.** If `P` is a replete full
subcategory of an ∞-topos `X` admitting a left exact reflector `L` (with no accessibility
assumption) and `fullSubcategory X P` is hypercomplete, then inside the topological part
`X' := fullSubcategory X (topologicalPart L)`, the restricted subcategory `P|_{topologicalPart L}`
coincides with `hypercompleteObjects X'`. -/
theorem restrictObjectProperty_eq_hypercompleteObjects_topologicalPart
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {P : ObjectProperty X.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) (hLex : IsLeftExact L)
    (hHyp : hypercompletion (fullSubcategory X P : SSet.{u + 1}) = ⊤) :
    restrictObjectProperty P (topologicalPart L) =
      hypercompleteObjects (fullSubcategory X (topologicalPart L) : SSet.{u + 1}) := by
  let Q := topologicalPart L
  let X' := (fullSubcategory X Q : SSet.{u + 1})
  let R_P := restrictObjectProperty P Q
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let : X'.Quasicategory := fullSubcategory_quasicategory Q
  let : (fullSubcategory X' R_P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory R_P
  obtain ⟨hle, L₁, L₂, hL₁, -, hL₂, hL₂_lex, hrefl⟩ :=
    restrict_topologicalPart_leftExact_and_reflectsIso hX hAdj hLex
  have hQ : IsInfinityTopos.{u, u + 1} X' := hL₁.isInfinityTopos hX
  have hP_conn : ConnectivityAmbient (fullSubcategory X P : SSet.{u + 1}) :=
    connectivityAmbient_of_leftExactLocalization hX hAdj (isFullyFaithful_fullSubcategory_ι P) hLex
  have hX''_conn : ConnectivityAmbient (fullSubcategory X' R_P : SSet.{u + 1}) :=
    connectivityAmbient_of_leftExactLocalization hQ hL₂
      (isFullyFaithful_fullSubcategory_ι R_P) hL₂_lex
  have hHyp'' : hypercompletion (fullSubcategory X' R_P : SSet.{u + 1}) = ⊤ :=
    hypercompletion_eq_top_of_categoricalEquivalence hX''_conn hP_conn
      (categoricalEquivalences.of_isIso (nestedIso hle).hom) hHyp
  refine le_antisymm ?_ ?_
  · -- `R_P ≤ hypercompleteObjects X'`: `L₂` sends `∞`-connective arrows of `X'` to `∞`-connective
    -- arrows of `X''`, which are equivalences by hypercompleteness of `X''`.
    have hall : ∀ y : (fullSubcategory X' R_P : SSet.{u + 1}) _⦋0⦌,
        y.val ∈ (hypercompletion X').obj (op ⦋0⦌) :=
      hL₂.forall_mem_hypercompletion_iff.2 fun a b s hs ↦
        isIso_homMk_of_hypercompletion_eq_top hHyp''
          (isNConnective_top_map hQ.connectivityAmbient hX''_conn hL₂ hL₂_lex hs)
    intro z hz
    induction z using HomotopyCategory.rec with
    | mk v =>
      let y : (fullSubcategory X' R_P : SSet.{u + 1}) _⦋0⦌ :=
        ⟨v, (mem_fullSubcategory_obj_zero R_P v).2 hz⟩
      exact (mem_hypercompletion_vertex_iff y.val).1 (hall y)
  · -- `hypercompleteObjects X' ≤ R_P`: every arrow inverted by `L₂` is `∞`-connective in `X'`
    -- by HTT Proposition 6.5.2.16, so a hypercomplete object sees its localization unit as an iso.
    have hinv_conn : ∀ {x y : X' _⦋0⦌} (s : Edge x y),
        IsIso (homMk (s.map L₂)) → IsNConnective ⊤ s :=
      (hQ.reflectsIsoOnMonomorphisms_iff hL₂_lex).1 hrefl
    have : R_P.IsClosedUnderIsomorphisms :=
      ⟨fun i hz ↦ P.prop_of_iso ((SSet.mapHomotopyCategory (fullSubcategory X Q).ι).mapIso i) hz⟩
    intro z hz
    induction z using HomotopyCategory.rec with
    | mk v =>
      obtain ⟨f, hf, hfloc⟩ := (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism
        R_P).1 ⟨L₂, hL₂⟩ v
      obtain ⟨ht, hs⟩ := (isLocalizationMorphism_iff_sees f).1 hfloc
      have hfinv : f ∈ invertedArrows L₂ := (mem_invertedArrows_iff_sees hL₂ f).2 hs
      have hfc : f ∈ infinityConnectiveEdges X' := by
        have hiso : IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv f)).map L₂)) :=
          (mem_invertedArrows_iff_isIso L₂ _).1 (by
            rwa [show SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv f)).edge = f from
              Equiv.symm_apply_apply _ _])
        exact hinv_conn _ hiso
      have hsees₀ : Sees (edgeSource f) f :=
        (congrArg (fun w ↦ Sees w f) hf).mpr (hz f hfc)
      have he : IsEquivalenceEdge f := isEquivalenceEdge_of_sees_endpoints hsees₀ (hs _ ht)
      have : IsIso (homMk (edgeOfSimplicialMap f)) := (isEquivalenceEdge_iff_edgeOf f).1 he
      have hz' : R_P (HomotopyCategory.mk (edgeSource f)) :=
        R_P.prop_of_iso (asIso (homMk (edgeOfSimplicialMap f))).symm ht
      exact (congrArg (fun w ↦ R_P (HomotopyCategory.mk w)) hf).mp hz'

/-- **HTT Remark 6.1.0.5 (replete full subcategory form).** Let `X` be an ∞-topos and let `P` be a
replete full subcategory admitting a left exact reflector `L` (with no accessibility assumption).
If `fullSubcategory X P` is hypercomplete, then `L` is automatically accessible
(`IsAccessibleLeftExactLocalization P L`) and `fullSubcategory X P` is an ∞-topos. -/
theorem isAccessibleLeftExactLocalization_of_hypercompletion_eq_top
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {P : ObjectProperty X.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory X P).ι) (hLex : IsLeftExact L)
    (hHyp : hypercompletion (fullSubcategory X P : SSet.{u + 1}) = ⊤) :
    IsAccessibleLeftExactLocalization P L := by
  let Q := topologicalPart L
  let X' := (fullSubcategory X Q : SSet.{u + 1})
  let R_P := restrictObjectProperty P Q
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let : X'.Quasicategory := fullSubcategory_quasicategory Q
  let : (fullSubcategory X' R_P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory R_P
  obtain ⟨hle, L₁, L₂, hL₁, -, hL₂, -, -⟩ :=
    restrict_topologicalPart_leftExact_and_reflectsIso hX hAdj hLex
  have hQ : IsInfinityTopos.{u, u + 1} X' := hL₁.isInfinityTopos hX
  have hEq : R_P = hypercompleteObjects X' :=
    restrictObjectProperty_eq_hypercompleteObjects_topologicalPart hX hAdj hLex hHyp
  -- Transport `L₂` along `hEq` to invoke HTT Proposition 6.5.2.8 (`HypercompletionExistence`).
  have hL₂_acc : IsAccessibleLeftExactLocalization R_P L₂ := by
    have key : ∀ {S : ObjectProperty X'.HomotopyCategory}
        (M : X' ⟶ (fullSubcategory X' S : SSet.{u + 1})),
        S = hypercompleteObjects X' →
        IsQuasicategoryLeftAdjoint M (fullSubcategory X' S).ι →
        IsAccessibleLeftExactLocalization S M := by
      rintro S M rfl hM
      exact hQ.isAccessibleLeftExactLocalization_hypercompleteObjects hM
    exact key L₂ hEq hL₂
  -- Accessible left exact localizations compose.
  exact hL₁.of_restrict hL₂_acc hle hAdj hLex

/-- **HTT Remark 6.1.0.5 (general localization of an ∞-topos).** Let `X` be an ∞-topos and let
`L : X ⟶ Y` be any left exact localization (with fully faithful right adjoint `R : Y ⟶ X`, and
**no accessibility assumption**). If `Y` is hypercomplete (`hypercompletion Y = ⊤`), then the
localization is automatically accessible (`∃ κ, IsKappaContinuousOfSize (L ≫ R) κ`) and `Y` is an
∞-topos (`IsInfinityTopos Y`). -/
theorem exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercompletion_eq_top
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ Y} {R : Y ⟶ X} (hAdj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) (hLex : IsLeftExact L)
    (hHyp : hypercompletion Y = ⊤) :
    (∃ κ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ R) κ) ∧ IsInfinityTopos.{u, u + 1} Y := by
  let P := essentialImageProperty (L ≫ R)
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun i ⟨y, ⟨e⟩⟩ ↦ ⟨y, ⟨e ≪≫ i⟩⟩⟩
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨q, hq, hqCat⟩ := exists_equivalence_to_essentialImage_of_localization hAdj hR
    (NaturallyEquivalent.refl (L ≫ R))
  have hqCE : SSet.categoricalEquivalences q :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences q).1 hqCat
  obtain ⟨s, hs₁, hs₂⟩ := exists_homotopyInverse hqCE
  have hsCE : SSet.categoricalEquivalences s := categoricalEquivalences_of_homotopyInverse hs₁ hs₂
  have hAdj_qs : IsQuasicategoryLeftAdjoint q s :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hs₁ hs₂
  have hAdj_Lq : IsQuasicategoryLeftAdjoint (L ≫ q) (fullSubcategory X P).ι := by
    have h1 : IsQuasicategoryLeftAdjoint (L ≫ q) (s ≫ R) :=
      isQuasicategoryLeftAdjoint_comp L q R s hAdj hAdj_qs
    have hHomR : AreHomotopic (s ≫ R) (fullSubcategory X P).ι := by
      have h2 := hs₂.comp_right (fullSubcategory X P).ι
      rw [Category.id_comp, Category.assoc, hq] at h2
      exact h2
    exact h1.of_areHomotopic_right hHomR
  have hLex_q : IsLeftExact q := by
    let : Y.op.Quasicategory := quasicategory_op
    let : (fullSubcategory X P : SSet.{u + 1}).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op q _).2
      (isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
        ((SSet.categoricalEquivalences_op_iff q).2 hqCE))
  have hLex_Lq : IsLeftExact (L ≫ q) := hLex.comp hLex_q
  have hY_conn : ConnectivityAmbient Y :=
    connectivityAmbient_of_leftExactLocalization hX hAdj hR hLex
  have hP_conn : ConnectivityAmbient (fullSubcategory X P : SSet.{u + 1}) :=
    connectivityAmbient_of_leftExactLocalization hX hAdj_Lq
      (isFullyFaithful_fullSubcategory_ι P) hLex_Lq
  have hHypP : hypercompletion (fullSubcategory X P : SSet.{u + 1}) = ⊤ :=
    hypercompletion_eq_top_of_categoricalEquivalence hP_conn hY_conn hsCE hHyp
  have hAccP : IsAccessibleLeftExactLocalization P (L ≫ q) :=
    isAccessibleLeftExactLocalization_of_hypercompletion_eq_top hX hAdj_Lq hLex_Lq hHypP
  have hToposP : IsInfinityTopos.{u, u + 1} (fullSubcategory X P : SSet.{u + 1}) :=
    hAccP.isInfinityTopos hX
  have hEndEq : (L ≫ q) ≫ (fullSubcategory X P).ι = L ≫ R := by
    rw [Category.assoc, hq]
  exact ⟨hEndEq ▸ hAccP.accessible, isInfinityTopos_of_categoricalEquivalence hsCE hToposP⟩

/-- **HTT Remark 6.1.0.5.** For any small ∞-category `C`, every hypercomplete left exact
localization of the `S`-valued presheaf ∞-category `P(C)` (`PresheafAmbient.presheaves C`, the
presheaf model of HTT Definition 6.1.0.4) is automatically accessible and hence an ∞-topos. -/
theorem exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_presheaves
    {C : SSet.{u}} [C.Quasicategory] {Y : SSet.{u + 1}} [Y.Quasicategory]
    {L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ Y}
    {R : Y ⟶ PresheafAmbient.presheaves.{u, u + 1} C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hLex : IsLeftExact L) (hHyp : hypercompletion Y = ⊤) :
    (∃ κ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ R) κ) ∧ IsInfinityTopos.{u, u + 1} Y := by
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
      (functorSimplicialSet_quasicategory _ _)
  have hP : IsInfinityTopos.{u, u + 1} (PresheafAmbient.presheaves.{u, u + 1} C) :=
    isInfinityTopos_of_iso_presheaves (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).symm
  exact exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercompletion_eq_top
    hP hAdj hR hLex hHyp

/-- **HTT Remark 6.1.0.5 (printed presheaf model `presheaves C`).** Every hypercomplete left exact
localization of `presheaves C` for a small ∞-category `C` is automatically accessible and hence an
∞-topos. -/
theorem exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_printedPresheaves
    {C : SSet.{u}} [C.Quasicategory] {Y : SSet.{u + 1}} [Y.Quasicategory]
    {L : presheaves C ⟶ Y} {R : Y ⟶ presheaves C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hLex : IsLeftExact L) (hHyp : hypercompletion Y = ⊤) :
    (∃ κ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ R) κ) ∧ IsInfinityTopos.{u, u + 1} Y := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hP : IsInfinityTopos.{u, u + 1} (presheaves C) :=
    isInfinityTopos_of_iso_presheaves (Iso.refl (presheaves C))
  exact exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercompletion_eq_top
    hP hAdj hR hLex hHyp

end HypercompleteSpaceValued

end

end HigherToposTheory
