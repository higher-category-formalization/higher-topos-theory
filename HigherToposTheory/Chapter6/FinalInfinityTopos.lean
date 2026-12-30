module

public import HigherToposTheory.Chapter6.GeometricMorphismCategories
public import HigherToposTheory.Chapter6.LTopCoherentNerve
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.RTopMembership

import HigherToposTheory.Chapter1.OppositeTerminal
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.ToposShape.PointInitiality
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality

/-!
# Spaces as the final ∞-topos (HTT Proposition 6.3.4.1)

Formalization of [HTT Proposition 6.3.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628)
(April 9, 2017, printed p. 610):

1. **Contractibility of `Fun^*(𝒮, X)` and `Fun_*(X, 𝒮)`.**
   For every ∞-topos `X : SSet.{u + 1}` (`IsInfinityTopos.{u, u + 1} X`):
   * `funInverseImages.{u, u + 1} Y X` coincides as a subcomplex of `Fun(Y, X)` with
     `inverseImageFunctors Y X` whenever `X` and `Y` are ∞-topoi
     (`funInverseImages_eq_inverseImageFunctors`, `funInverseImagesIsoInverseImageFunctors`).
   * Extending a constant representable functor at a final vertex of `X` along
     `printedYonedaEmbedding (Δ[0] : SSet.{u})` via HTT Lemma 5.1.5.5(2) and applying
     HTT Proposition 6.1.5.2 (`IsInfinityTopos.isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp`)
     produces an inverse image functor `spaces.{u} ⟶ X` sending the one-point space to a final
     object (`IsInfinityTopos.exists_isInverseImageFunctor_from_spaces`), and hence a geometric
     morphism `X ⟶ spaces.{u}` (`IsInfinityTopos.nonempty_geometricMorphism_to_spaces`).
   * Conversely, any `u`-small-colimit-preserving functor `spaces.{u} ⟶ X` is left exact precisely
     when it maps the one-point space to a final object of `X`
     (`IsInfinityTopos.isLeftExact_from_spaces_iff_isFinal`,
     `IsInfinityTopos.isInverseImageFunctor_from_spaces_iff`), and any two inverse image functors
     `spaces.{u} ⟶ X` (as well as any two geometric morphisms `X ⟶ spaces.{u}`) are homotopic
     (`IsInfinityTopos.areHomotopic_of_isInverseImageFunctor_from_spaces`,
     `areHomotopic_inverseImage_to_spaces`, `areHomotopic_pushforward_to_spaces`).
   * Every mapping space in `Fun^*(spaces.{u}, X)` is contractible, so every vertex is strongly
     final and HTT Proposition 1.2.12.9 (`fullSubcategory_stronglyFinal_contractibleKan`) implies
     that `funInverseImages.{u, u + 1} spaces.{u} X` is a nonempty Kan complex whose terminal
     projection is a trivial Kan fibration (`IsInfinityTopos.kanComplex_funInverseImages_spaces`,
     `IsInfinityTopos.trivialKanFibrations_terminal_from_funInverseImages_spaces`), with evaluation
     at the point inducing a homotopy equivalence onto the full subcategory of final objects of `X`
     (`funInverseImagesToFinalObjects`, `hasSimplicialHomotopyInverse_funInverseImagesToFinalObjects`).
   * Transporting along the HTT Remark 6.3.1.11 antiequivalence
     (`exists_funGeometricMorphisms_antiequivalence`) yields the same contractible Kan complex
     structure on `funGeometricMorphisms.{u, u + 1} X spaces.{u}` and
     `ClosedComplementSubtopos.geometricMorphisms X spaces.{u}`
     (`IsInfinityTopos.kanComplex_funGeometricMorphisms_spaces`,
     `IsInfinityTopos.trivialKanFibrations_terminal_from_funGeometricMorphisms_spaces`).

2. **Finality of `spaces.{u}` in `RTop` and dual initiality in `LTop`.**
   * `rTopSubcategory` and `rTopSimplicial` realize `ProperGeometricMorphisms.rTop.{u}` as the
     coherent nerve of a Kan-enriched subcategory of `catInfinitySimplicial.{u + 1}` (`rTopNerveIso`)
     whose enriched hom from `X` to `Y` is isomorphic to the lifted equivalence core of
     `funGeometricMorphisms.{u, u + 1} X Y` (`rTopHomIso`, `kanComplex_rTopSimplicial_hom`).
   * Combining contractibility of `Fun_*(X, 𝒮)` (resp. `Fun^*(𝒮, X)`) with HTT Theorem 2.2.0.1 /
     Remark 1.2.12.2 (`isHFinal_iff_isHFinal_coherentNerve`,
     `isHInitial_iff_isHInitial_coherentNerve`) and Corollary 1.2.12.5 proves that `spaces.{u}` is
     both H-final and strongly final in `ProperGeometricMorphisms.rTop.{u}`
     (`isHFinal_spaces_rTop`, `isFinal_spaces_rTop`), and dually both H-initial and strongly initial
     in `LTop.{u}` (`isHInitial_spaces_LTop`, `isInitial_spaces_LTop`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial HasSimplicialHomotopyInverse leftMappingSpace)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Agreement of `funInverseImages` and `inverseImageFunctors` -/

/-- Between ∞-topoi `X` and `Y` in `SSet.{u + 1}`, the subcomplex
`funInverseImages.{u, u + 1} Y X` of `Fun(Y, X)` coincides strictly with
`inverseImageFunctors Y X`. -/
theorem funInverseImages_eq_inverseImageFunctors {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y) :
    funInverseImages.{u, u + 1} Y X = inverseImageFunctors Y X := by
  have hiff (z : (functorSimplicialSet Y X) _⦋0⦌) :
      z ∈ (funInverseImages.{u, u + 1} Y X).obj (op ⦋0⦌) ↔
        IsInverseImageFunctor ((functionSpaceVertexEquiv Y X).symm z) := by
    let g : Y ⟶ X := (functionSpaceVertexEquiv Y X).symm z
    have hz : (functorSimplicialSetVertexEquiv Y X).symm g = z := by
      rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact Equiv.apply_symm_apply _ z
    exact (iff_of_eq (congrArg (· ∈ (funInverseImages.{u, u + 1} Y X).obj (op ⦋0⦌)) hz.symm)).trans
      (mem_funInverseImages_symm_iff_preservesSmallColimits_and_isLeftExact hX hY g)
  apply le_antisymm
  · rw [← Subfunctor.range_ι (funInverseImages.{u, u + 1} Y X)]
    exact range_le_inverseImageFunctors (funInverseImages.{u, u + 1} Y X).ι
      fun t ↦ (hiff t.val).1 t.property
  · rw [← Subfunctor.range_ι (inverseImageFunctors Y X)]
    exact range_le_fullSubcategory_of_vertices _ (inverseImageFunctors Y X).ι
      fun t ↦ (mem_fullSubcategory_obj_zero _ t.val).1
        ((hiff t.val).2 (mem_inverseImageFunctors.1 t.property))

/-- Canonical isomorphism between `funInverseImages.{u, u + 1} Y X` and `inverseImageFunctors Y X`
for ∞-topoi `X` and `Y`. -/
@[expose]
def funInverseImagesIsoInverseImageFunctors {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y) :
    (funInverseImages.{u, u + 1} Y X : SSet.{u + 1}) ≅
      (inverseImageFunctors Y X : SSet.{u + 1}) where
  hom := Subcomplex.homOfLE (X := (ihom Y).obj X)
    (funInverseImages_eq_inverseImageFunctors hX hY).le
  inv := Subcomplex.homOfLE (X := (ihom Y).obj X)
    (funInverseImages_eq_inverseImageFunctors hX hY).ge
  hom_inv_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro _
    rfl

@[reassoc (attr := simp)]
theorem funInverseImagesIsoInverseImageFunctors_hom_ι {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y) :
    (funInverseImagesIsoInverseImageFunctors hX hY).hom ≫ (inverseImageFunctors Y X).ι =
      (funInverseImages.{u, u + 1} Y X).ι :=
  Subcomplex.homOfLE_ι (X := (ihom Y).obj X)
    (funInverseImages_eq_inverseImageFunctors hX hY).le

@[reassoc (attr := simp)]
theorem funInverseImagesIsoInverseImageFunctors_inv_ι {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y) :
    (funInverseImagesIsoInverseImageFunctors hX hY).inv ≫ (funInverseImages.{u, u + 1} Y X).ι =
      (inverseImageFunctors Y X).ι :=
  Subcomplex.homOfLE_ι (X := (ihom Y).obj X)
    (funInverseImages_eq_inverseImageFunctors hX hY).ge

/-! ### Section 2: Existence, characterization, and essential uniqueness of `𝒮 ⟶ X` and `X ⟶ 𝒮` -/

private theorem isFinal_of_isTerminal {T : SSet.{v}} (hT : IsTerminal T) (t : T _⦋0⦌) :
    IsFinal T t :=
  fun n _ _ ↦ ⟨hT.from Δ[n + 1], hT.hom_ext _ _⟩

private theorem admitsFiniteColimits_op_of_isTerminal {T : SSet.{v}} [T.Quasicategory]
    (hT : IsTerminal T) : AdmitsFiniteColimits T.op := by
  have : T.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : T.op.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let hTop : IsTerminal T.op := isTerminalOpOfIsTerminal hT
  let hTopOp : IsTerminal T.op.op := isTerminalOpOfIsTerminal hTop
  intro K _ p
  let pBar : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ T.op := hTop.from _
  refine ⟨pBar, hTop.hom_ext _ _, (isColimitDiagram_iff_isLimitDiagram_opposite pBar).2 ?_⟩
  exact isLimitDiagram_of_forall_isFinal _ (fun _ ↦ isFinal_of_isTerminal hTopOp _)

private theorem const_app_zero {A B : SSet.{v}} (b : B _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const b : A ⟶ B).app (op ⦋0⦌) a = b := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext i; fin_cases i; rfl
  rw [hid, op_id, B.map_id]
  rfl

private theorem isLeftExact_const_of_isTerminal {T X : SSet.{v}} [T.Quasicategory]
    [X.Quasicategory] (hT : IsTerminal T) {t : X _⦋0⦌} (ht : IsFinal X t) :
    IsLeftExact (SSet.const t : T ⟶ X) := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_of_isTerminal hT) (SSet.const t)).2 fun _ _ q _ ↦ ?_
  refine isLimitDiagram_of_forall_isFinal (q ≫ SSet.const t) fun z ↦ ?_
  change IsFinal X ((SSet.const t : T ⟶ X).app (op ⦋0⦌) (q.app (op ⦋0⦌) z))
  rw [const_app_zero]
  exact ht

/-- Every ∞-topos `X : SSet.{u + 1}` has a final object. -/
theorem IsInfinityTopos.exists_isFinal {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : ∃ t : X _⦋0⦌, IsFinal X t := by
  obtain ⟨C, _, L, R, adj, hR, -⟩ := hX
  let e : printedPresheaves C ≅ PresheafAmbient.presheaves.{u, u + 1} C :=
    (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).symm
  let ptP : (printedPresheaves C) _⦋0⦌ :=
    functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan onePointSpace.{u}))
  have hfinP : IsFinal (printedPresheaves C) ptP :=
    SliceClassification.isFinal_functor_of_pointwise fun z ↦ by
      rw [evalAtVertex_app_functionSpaceVertexEquiv, const_app_zero]
      exact isFinal_onePointSpace.{u}
  have hfinAmb : IsFinal (PresheafAmbient.presheaves.{u, u + 1} C) (e.hom.app (op ⦋0⦌) ptP) :=
    (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_iso e ptP).2 ((SimplicialMap.isHFinal_iff_isFinal ptP).2 hfinP))
  exact adj.exists_isFinal hR ⟨_, hfinAmb⟩

/-- For any final object `t` of an ∞-topos `X`, there exists an inverse image functor
`f : spaces.{u} ⟶ X` whose value at `spaces.ofKan onePointSpace.{u}` is isomorphic to `t` in the
homotopy category of `X`. -/
theorem IsInfinityTopos.exists_isInverseImageFunctor_from_spaces_at {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t) :
    ∃ f : spaces.{u} ⟶ X, IsInverseImageFunctor f ∧
      Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) ≅
        HomotopyCategory.mk t) := by
  have : X.Quasicategory := hX.quasicategory_ambient
  let A : SSet.{u} := Δ[0]
  have : A.Quasicategory := quasicategory_stdSimplex 0
  let LA : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj A
  have : LA.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  let hTermLA : IsTerminal LA :=
    IsTerminal.ofUniqueHom
      (fun _ ↦ SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0)))
      (fun _ _ ↦ by
        ext n x
        apply ULift.ext
        exact stdSimplex.objEquiv.injective (by ext; simp))
  obtain ⟨T, hT_rep, hT_kan⟩ :=
    PresheafUniversalProperty.exists_isPointwiseLeftKan_printedYonedaRepresentables
      A hX.admitsSmallColimits (SSet.const t)
  have hT_colim : PresheafAmbient.PreservesSmallColimits.{u} T :=
    PresheafUniversalProperty.preservesSmallColimits_of_isPointwiseLeftKan A hT_kan
  have hT_yon : printedYonedaEmbedding A ≫ T = SSet.const t := by
    rw [← toFullVertexImage_ι (printedYonedaEmbedding A), Category.assoc, hT_rep, SSet.comp_const]
  have hT_lex : IsLeftExact T :=
    hX.isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp
      (admitsFiniteColimits_op_of_isTerminal stdSimplex.isTerminalObj₀) hT_colim
      (hT_yon.symm ▸ isLeftExact_const_of_isTerminal hTermLA ht)
  let f : spaces.{u} ⟶ X := presheaves.pointIso.{u}.inv ≫ T
  have hf_colim : PresheafAmbient.PreservesSmallColimits.{u} f := by
    intro K _ q hq
    have hq' : IsColimitDiagram (q ≫ presheaves.pointIso.{u}.inv) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso presheaves.pointIso.{u}.inv) q).2 hq
    exact (congrArg IsColimitDiagram (Category.assoc q _ T)).mp (hT_colim _ hq')
  have hf_lex : IsLeftExact f :=
    (isLeftExact_of_isIso presheaves.pointIso.{u}.inv).comp hT_lex
  have hf_inv : IsInverseImageFunctor f := ⟨hf_colim, hf_lex⟩
  exact ⟨f, hf_inv, ToposShape.nonempty_iso_of_isFinal (hf_inv.isFinal isFinal_onePointSpace.{u}) ht⟩

/-- **Existence of inverse image functors `𝒮 ⟶ X` (HTT Proposition 6.3.4.1).**
For every ∞-topos `X`, there exists an inverse image functor `spaces.{u} ⟶ X`. -/
theorem IsInfinityTopos.exists_isInverseImageFunctor_from_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ f : spaces.{u} ⟶ X, IsInverseImageFunctor f := by
  obtain ⟨t, ht⟩ := hX.exists_isFinal
  obtain ⟨f, hf, -⟩ := hX.exists_isInverseImageFunctor_from_spaces_at ht
  exact ⟨f, hf⟩

private theorem areHomotopic_of_preservesSmallColimits_and_isFinal {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {f g : spaces.{u} ⟶ X}
    (hf_colim : PresheafAmbient.PreservesSmallColimits.{u} f)
    (hf_fin : IsFinal X (f.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})))
    (hg_colim : PresheafAmbient.PreservesSmallColimits.{u} g)
    (hg_fin : IsFinal X (g.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u}))) :
    AreHomotopic f g := by
  have : X.Quasicategory := hX.quasicategory_ambient
  have : ((ihom spaces.{u}).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hfg := ToposShape.nonempty_unique_hom_of_isWeaklyContractible
    (ToposShape.isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits
      hX.admitsSmallColimits hf_colim hg_fin)
  have hgf := ToposShape.nonempty_unique_hom_of_isWeaklyContractible
    (ToposShape.isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits
      hX.admitsSmallColimits hg_colim hf_fin)
  have hff := ToposShape.nonempty_unique_hom_of_isWeaklyContractible
    (ToposShape.isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits
      hX.admitsSmallColimits hf_colim hf_fin)
  have hgg := ToposShape.nonempty_unique_hom_of_isWeaklyContractible
    (ToposShape.isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits
      hX.admitsSmallColimits hg_colim hg_fin)
  obtain ⟨ufg⟩ := hfg
  obtain ⟨ugf⟩ := hgf
  obtain ⟨uff⟩ := hff
  obtain ⟨ugg⟩ := hgg
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨⟨ufg.default, ugf.default,
    (uff.uniq _).trans (uff.uniq _).symm,
    (ugg.uniq _).trans (ugg.uniq _).symm⟩⟩

/-- **Characterization via final objects (HTT Proposition 6.3.4.1 proof).**
For an ∞-topos `X` and a `u`-small-colimit-preserving functor `f : spaces.{u} ⟶ X`, left exactness
of `f` is equivalent to `f` sending `onePointSpace` to a final vertex of `X`. -/
theorem IsInfinityTopos.isLeftExact_from_spaces_iff_isFinal {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {f : spaces.{u} ⟶ X}
    (hf : PresheafAmbient.PreservesSmallColimits.{u} f) :
    IsLeftExact f ↔ IsFinal X (f.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) := by
  constructor
  · intro hlex
    exact IsInverseImageFunctor.isFinal ⟨hf, hlex⟩ isFinal_onePointSpace.{u}
  · intro hfin
    have : X.Quasicategory := hX.quasicategory_ambient
    obtain ⟨f₀, hf₀⟩ := hX.exists_isInverseImageFunctor_from_spaces
    have hHom := areHomotopic_of_preservesSmallColimits_and_isFinal hX
      hf₀.1 (hf₀.isFinal isFinal_onePointSpace.{u}) hf hfin
    exact isLeftExact_of_areHomotopic_of_finiteLimits admitsFiniteColimits_op_spaces hHom hf₀.2

/-- A functor `f : spaces.{u} ⟶ X` into an ∞-topos `X` is an inverse image functor if and only if
it preserves `u`-small colimits and maps the one-point space to a final object of `X`. -/
theorem IsInfinityTopos.isInverseImageFunctor_from_spaces_iff {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (f : spaces.{u} ⟶ X) :
    IsInverseImageFunctor f ↔
      PresheafAmbient.PreservesSmallColimits.{u} f ∧
        IsFinal X (f.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) :=
  and_congr_right fun hf ↦ hX.isLeftExact_from_spaces_iff_isFinal hf

/-- **Existence of a geometric morphism `X ⟶ 𝒮` (HTT Proposition 6.3.4.1).**
Every ∞-topos `X` admits a geometric morphism to `spaces.{u}`. -/
theorem IsInfinityTopos.nonempty_geometricMorphism_to_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    Nonempty (GeometricMorphism.{u, u + 1} X spaces.{u}) := by
  obtain ⟨f, hf_colim, hf_lex⟩ := hX.exists_isInverseImageFunctor_from_spaces
  obtain ⟨g, hadj⟩ := isInfinityTopos_spaces.{u}.exists_rightAdjoint hX hf_colim
  exact ⟨⟨hX, isInfinityTopos_spaces.{u}, g, f, hadj, hf_lex⟩⟩

/-- Every ∞-topos `X` admits a direct-image functor `X ⟶ spaces.{u}` satisfying
`ClosedComplementSubtopos.IsGeometricMorphism`. -/
theorem IsInfinityTopos.exists_isGeometricMorphism_to_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ g : X ⟶ spaces.{u}, ClosedComplementSubtopos.IsGeometricMorphism g := by
  obtain ⟨φ⟩ := hX.nonempty_geometricMorphism_to_spaces
  exact ⟨φ.pushforward, φ.inverseImage, φ.adjunction, φ.leftExact⟩

/-- **Essential uniqueness of inverse image functors `𝒮 ⟶ X` (HTT Proposition 6.3.4.1).**
Any two inverse image functors `spaces.{u} ⟶ X` into an ∞-topos `X` are homotopic. -/
theorem IsInfinityTopos.areHomotopic_of_isInverseImageFunctor_from_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {f₁ f₂ : spaces.{u} ⟶ X}
    (hf₁ : IsInverseImageFunctor f₁) (hf₂ : IsInverseImageFunctor f₂) :
    AreHomotopic f₁ f₂ :=
  areHomotopic_of_preservesSmallColimits_and_isFinal hX
    hf₁.1 (hf₁.isFinal isFinal_onePointSpace.{u})
    hf₂.1 (hf₂.isFinal isFinal_onePointSpace.{u})

/-- Any two geometric morphisms `X ⟶ spaces.{u}` have homotopic inverse images. -/
theorem areHomotopic_inverseImage_to_spaces {X : SSet.{u + 1}}
    (φ ψ : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    AreHomotopic φ.inverseImage ψ.inverseImage :=
  φ.sourceTopos.areHomotopic_of_isInverseImageFunctor_from_spaces
    (IsInverseImageFunctor.of_geometricMorphism φ)
    (IsInverseImageFunctor.of_geometricMorphism ψ)

/-- Any two geometric morphisms `X ⟶ spaces.{u}` have homotopic direct images (pushforwards). -/
theorem areHomotopic_pushforward_to_spaces {X : SSet.{u + 1}}
    (φ ψ : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    AreHomotopic φ.pushforward ψ.pushforward :=
  (φ.areHomotopic_pushforward_iff_inverseImage ψ).2 (areHomotopic_inverseImage_to_spaces φ ψ)

/-- Any two geometric-morphism direct images `X ⟶ spaces.{u}` out of an ∞-topos `X` are
homotopic. -/
theorem IsInfinityTopos.areHomotopic_of_isGeometricMorphism_to_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {g₁ g₂ : X ⟶ spaces.{u}}
    (hg₁ : ClosedComplementSubtopos.IsGeometricMorphism g₁)
    (hg₂ : ClosedComplementSubtopos.IsGeometricMorphism g₂) :
    AreHomotopic g₁ g₂ := by
  rcases hg₁ with ⟨f₁, hadj₁, hlex₁⟩
  rcases hg₂ with ⟨f₂, hadj₂, hlex₂⟩
  exact areHomotopic_pushforward_to_spaces
    ⟨hX, isInfinityTopos_spaces.{u}, g₁, f₁, hadj₁, hlex₁⟩
    ⟨hX, isInfinityTopos_spaces.{u}, g₂, f₂, hadj₂, hlex₂⟩

/-! ### Section 3: Contractible Kan complexes `Fun^*(𝒮, X)` and `Fun_*(X, 𝒮)` -/

private theorem trivialKanFibrations_toPoint_iff_terminal {A : SSet.{v}} :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from A) ↔
      trivialKanFibrations (terminal.from A) := by
  let tIso : (Δ[0] : SSet.{v}) ≅ (⊤_ SSet.{v}) :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  let arrIso : Arrow.mk (stdSimplex.isTerminalObj₀.from A) ≅ Arrow.mk (terminal.from A) :=
    Arrow.isoMk (Iso.refl A) tIso (terminalIsTerminal.hom_ext _ _)
  exact trivialKanFibrations.arrow_mk_iso_iff arrIso

private theorem isWeaklyContractible_of_trivialKanFibrations_terminal {A : SSet.{v}}
    [A.KanComplex] (h : trivialKanFibrations (terminal.from A)) :
    IsWeaklyContractible A :=
  (simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations A).2 h

private theorem categoricalEquivalences_toPoint_of_trivialKanFibrations_terminal {A : SSet.{v}}
    (h : trivialKanFibrations (terminal.from A)) :
    SSet.categoricalEquivalences (stdSimplex.isTerminalObj₀.from A) := by
  have h0 : trivialKanFibrations (stdSimplex.isTerminalObj₀.from A) :=
    trivialKanFibrations_toPoint_iff_terminal.2 h
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h0
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms h0

open SSet.modelCategoryQuillen in
private theorem kanComplex_and_trivialKan_of_categoricalEquivalences_toPoint {A : SSet.{v}}
    [A.Quasicategory] (h : SSet.categoricalEquivalences (stdSimplex.isTerminalObj₀.from A)) :
    A.KanComplex ∧ trivialKanFibrations (terminal.from A) := by
  let tIso : (Δ[0] : SSet.{v}) ≅ (⊤_ SSet.{v}) :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have hEqTerm : SSet.categoricalEquivalences (terminal.from A) := by
    have hfac : terminal.from A = stdSimplex.isTerminalObj₀.from A ≫ tIso.hom :=
      terminalIsTerminal.hom_ext _ _
    rw [hfac]
    exact SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _)
  have hTriv : trivialKanFibrations (terminal.from A) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← SSet.categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨(SSet.quasicategory_iff_categoricalFibrations_terminal_from A).1 inferInstance,
      hEqTerm⟩
  have hKan : A.KanComplex := by
    have hrlp := hTriv
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hrlp
    change HomotopicalAlgebra.Fibration (terminal.from A)
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro B C j hj
    exact hrlp j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj)
  exact ⟨hKan, hTriv⟩

private theorem isFinal_every_vertex_funInverseImages {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    (v : (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1}) _⦋0⦌) :
    IsFinal (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1}) v := by
  have : X.Quasicategory := hX.quasicategory_ambient
  have : (functorSimplicialSet spaces.{u} X).Quasicategory :=
    functorSimplicialSet_quasicategory spaces.{u} X
  let Q := funInverseImages.{u, u + 1} spaces.{u} X
  have : (Q : SSet.{u + 1}).Quasicategory := quasicategory_funInverseImages spaces.{u} X
  rw [LeanFormalizations.Quasicategories.isFinal_iff_rlp_monomorphisms_rightMappingSpace]
  intro u
  have hu_mem : u.val ∈ (inverseImageFunctors spaces.{u} X).obj (op ⦋0⦌) := by
    rw [← funInverseImages_eq_inverseImageFunctors hX isInfinityTopos_spaces.{u}]
    exact u.property
  have hv_mem : v.val ∈ (inverseImageFunctors spaces.{u} X).obj (op ⦋0⦌) := by
    rw [← funInverseImages_eq_inverseImageFunctors hX isInfinityTopos_spaces.{u}]
    exact v.property
  have hu : IsInverseImageFunctor ((functionSpaceVertexEquiv spaces.{u} X).symm u.val) :=
    mem_inverseImageFunctors.1 hu_mem
  have hv : IsInverseImageFunctor ((functionSpaceVertexEquiv spaces.{u} X).symm v.val) :=
    mem_inverseImageFunctors.1 hv_mem
  have hLeft : IsWeaklyContractible (leftMappingSpace u.val v.val) := by
    let u₀ : ((ihom spaces.{u}).obj X) _⦋0⦌ := u.val
    let v₀ : ((ihom spaces.{u}).obj X) _⦋0⦌ := v.val
    have h1 := ToposShape.isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits
      hX.admitsSmallColimits hu.1 (hv.isFinal isFinal_onePointSpace.{u})
    exact Eq.mp (congrArg IsWeaklyContractible (congrArg₂ leftMappingSpace
      (Equiv.apply_symm_apply (functionSpaceVertexEquiv spaces.{u} X) u₀)
      (Equiv.apply_symm_apply (functionSpaceVertexEquiv spaces.{u} X) v₀))) h1
  have hRightSharedAmb : IsWeaklyContractible
      (LeanFormalizations.Quasicategories.rightMappingSpace u.val v.val) :=
    (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace
      u.val v.val).1 hLeft
  have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap Q.ι u v) :=
    isIso_rightMappingSpaceMap_fullSubcategory_ι
      (C := functorSimplicialSet spaces.{u} X) _ u v
  have hRightSub : IsWeaklyContractible
      (LeanFormalizations.Quasicategories.rightMappingSpace u v) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences.of_isIso
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap Q.ι u v))).2 hRightSharedAmb
  have : (LeanFormalizations.Quasicategories.rightMappingSpace u v).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex u v
  have hTriv : trivialKanFibrations
      (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace u v)) :=
    (simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations _).1 hRightSub
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  exact hTriv

/-- For every ∞-topos `X`, `funInverseImages.{u, u + 1} spaces.{u} X` has at least one vertex. -/
theorem IsInfinityTopos.nonempty_funInverseImages_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    Nonempty ((funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1}) _⦋0⦌) := by
  obtain ⟨φ⟩ := hX.nonempty_geometricMorphism_to_spaces
  exact ⟨φ.inverseImageVertex⟩

open SSet.modelCategoryQuillen in
private theorem contractibleKan_funInverseImages_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1}).KanComplex ∧
      trivialKanFibrations
        (terminal.from (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1})) := by
  let Q : SSet.{u + 1} := (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1})
  obtain ⟨v₀⟩ := hX.nonempty_funInverseImages_spaces
  obtain ⟨hKanF, hFibF⟩ := fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk v₀, (stronglyFinal_iff_isFinal _).2
      (isFinal_every_vertex_funInverseImages hX v₀)⟩
  let e : (fullSubcategory Q (stronglyFinal Q) : SSet.{u + 1}) ≅ Q :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := Subtype.val
        invFun := fun σ ↦ ⟨σ, fun _ ↦ (stronglyFinal_iff_isFinal _).2
          (isFinal_every_vertex_funInverseImages hX _)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (by intros; rfl)
  let arrIso : Arrow.mk (terminal.from Q) ≅
      Arrow.mk (terminal.from (fullSubcategory Q (stronglyFinal Q) : SSet.{u + 1})) :=
    Arrow.isoMk e.symm (Iso.refl _) (terminalIsTerminal.hom_ext _ _)
  exact ⟨HomotopicalAlgebra.isFibrant_of_fibration e.inv,
    (trivialKanFibrations.arrow_mk_iso_iff arrIso).2 hFibF⟩

/-- **HTT Proposition 6.3.4.1 (Kan complex part for `Fun^*(𝒮, X)`).**
For every ∞-topos `X`, `funInverseImages.{u, u + 1} spaces.{u} X` is a Kan complex. -/
theorem IsInfinityTopos.kanComplex_funInverseImages_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1}).KanComplex :=
  (contractibleKan_funInverseImages_spaces hX).1

/-- **HTT Proposition 6.3.4.1 (contractibility of `Fun^*(𝒮, X)`).**
For every ∞-topos `X`, the terminal projection from `funInverseImages.{u, u + 1} spaces.{u} X`
is a trivial Kan fibration. -/
theorem IsInfinityTopos.trivialKanFibrations_terminal_from_funInverseImages_spaces
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    trivialKanFibrations
      (terminal.from (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1})) :=
  (contractibleKan_funInverseImages_spaces hX).2

/-- For every ∞-topos `X`, the unique map `funInverseImages.{u, u + 1} spaces.{u} X ⟶ Δ[0]` is a
trivial Kan fibration. -/
theorem IsInfinityTopos.trivialKanFibrations_toPoint_funInverseImages_spaces
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    trivialKanFibrations
      (stdSimplex.isTerminalObj₀.from
        (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1})) :=
  trivialKanFibrations_toPoint_iff_terminal.2
    hX.trivialKanFibrations_terminal_from_funInverseImages_spaces

/-- For every ∞-topos `X`, the unique map `funInverseImages.{u, u + 1} spaces.{u} X ⟶ Δ[0]` is a
categorical equivalence. -/
theorem IsInfinityTopos.categoricalEquivalences_toPoint_funInverseImages_spaces
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences
      (stdSimplex.isTerminalObj₀.from
        (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1})) :=
  categoricalEquivalences_toPoint_of_trivialKanFibrations_terminal
    hX.trivialKanFibrations_terminal_from_funInverseImages_spaces

/-- For every ∞-topos `X`, `funInverseImages.{u, u + 1} spaces.{u} X` is weakly contractible. -/
theorem IsInfinityTopos.isWeaklyContractible_funInverseImages_spaces
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    IsWeaklyContractible (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1}) := by
  have := hX.kanComplex_funInverseImages_spaces
  exact isWeaklyContractible_of_trivialKanFibrations_terminal
    hX.trivialKanFibrations_terminal_from_funInverseImages_spaces

open SSet.modelCategoryQuillen in
/-- `inverseImageFunctors spaces.{u} X` is a Kan complex for every ∞-topos `X`. -/
theorem IsInfinityTopos.kanComplex_inverseImageFunctors_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (inverseImageFunctors spaces.{u} X : SSet.{u + 1}).KanComplex := by
  have := hX.kanComplex_funInverseImages_spaces
  exact HomotopicalAlgebra.isFibrant_of_fibration
    (funInverseImagesIsoInverseImageFunctors hX isInfinityTopos_spaces.{u}).inv

/-- The terminal projection from `inverseImageFunctors spaces.{u} X` is a trivial Kan fibration for
every ∞-topos `X`. -/
theorem IsInfinityTopos.trivialKanFibrations_terminal_from_inverseImageFunctors_spaces
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    trivialKanFibrations (terminal.from (inverseImageFunctors spaces.{u} X : SSet.{u + 1})) := by
  let e := funInverseImagesIsoInverseImageFunctors hX isInfinityTopos_spaces.{u}
  let arrIso : Arrow.mk (terminal.from (inverseImageFunctors spaces.{u} X : SSet.{u + 1})) ≅
      Arrow.mk (terminal.from (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1})) :=
    Arrow.isoMk e.symm (Iso.refl _) (terminalIsTerminal.hom_ext _ _)
  exact (trivialKanFibrations.arrow_mk_iso_iff arrIso).2
    hX.trivialKanFibrations_terminal_from_funInverseImages_spaces

/-- **Evaluation at the point into final objects (HTT Proposition 6.3.4.1 proof).**
Evaluating an inverse image functor `spaces.{u} ⟶ X` at `spaces.ofKan onePointSpace.{u}` lands in
the full subcategory of strongly final objects of `X`. -/
@[expose]
def funInverseImagesToFinalObjects {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1}) ⟶
      (fullSubcategory X (stronglyFinal X) : SSet.{u + 1}) :=
  Subcomplex.lift
    ((funInverseImages.{u, u + 1} spaces.{u} X).ι ≫
      evalAtVertex (spaces.ofKan onePointSpace.{u}) X)
    (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      have hv_mem : v.val ∈ (inverseImageFunctors spaces.{u} X).obj (op ⦋0⦌) := by
        rw [← funInverseImages_eq_inverseImageFunctors hX isInfinityTopos_spaces.{u}]
        exact v.property
      have hv : IsInverseImageFunctor ((functionSpaceVertexEquiv spaces.{u} X).symm v.val) :=
        mem_inverseImageFunctors.1 hv_mem
      refine (stronglyFinal_iff_isFinal _).2 ?_
      change IsFinal X (evalAtVertex (spaces.ofKan onePointSpace.{u}) X |>.app (op ⦋0⦌) v.val)
      have hval : v.val = functionSpaceVertexEquiv spaces.{u} X
          ((functionSpaceVertexEquiv spaces.{u} X).symm v.val) :=
        (Equiv.apply_symm_apply _ v.val).symm
      rw [hval, evalAtVertex_app_functionSpaceVertexEquiv]
      exact hv.isFinal isFinal_onePointSpace.{u})

@[reassoc (attr := simp)]
theorem funInverseImagesToFinalObjects_ι {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    funInverseImagesToFinalObjects hX ≫ (fullSubcategory X (stronglyFinal X)).ι =
      (funInverseImages.{u, u + 1} spaces.{u} X).ι ≫
        evalAtVertex (spaces.ofKan onePointSpace.{u}) X :=
  Subcomplex.lift_ι _ _

/-- Evaluation at the one-point space is a categorical equivalence from `Fun^*(𝒮, X)` onto the full
subcategory of final objects of `X`. -/
theorem categoricalEquivalences_funInverseImagesToFinalObjects {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences (funInverseImagesToFinalObjects hX) := by
  obtain ⟨t, ht⟩ := hX.exists_isFinal
  have hFinTriv := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).2 ht⟩).2
  have hFinEq : SSet.categoricalEquivalences
      (stdSimplex.isTerminalObj₀.from (fullSubcategory X (stronglyFinal X) : SSet.{u + 1})) :=
    categoricalEquivalences_toPoint_of_trivialKanFibrations_terminal hFinTriv
  apply SSet.categoricalEquivalences.of_postcomp (funInverseImagesToFinalObjects hX)
    (stdSimplex.isTerminalObj₀.from _) hFinEq
  rw [stdSimplex.isTerminalObj₀.hom_ext
    (funInverseImagesToFinalObjects hX ≫ stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.from _)]
  exact hX.categoricalEquivalences_toPoint_funInverseImages_spaces

/-- Evaluation at the one-point space has a simplicial homotopy inverse between the Kan complexes
`Fun^*(𝒮, X)` and `fullSubcategory X (stronglyFinal X)`. -/
theorem hasSimplicialHomotopyInverse_funInverseImagesToFinalObjects {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    HasSimplicialHomotopyInverse (funInverseImagesToFinalObjects hX) := by
  obtain ⟨t, ht⟩ := hX.exists_isFinal
  have := hX.kanComplex_funInverseImages_spaces
  have := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).2 ht⟩).1
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalences_funInverseImagesToFinalObjects hX)

/-- For every ∞-topos `X`, `funGeometricMorphisms.{u, u + 1} X spaces.{u}` has at least one
vertex. -/
theorem IsInfinityTopos.nonempty_funGeometricMorphisms_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    Nonempty ((funGeometricMorphisms.{u, u + 1} X spaces.{u} : SSet.{u + 1}) _⦋0⦌) := by
  obtain ⟨φ⟩ := hX.nonempty_geometricMorphism_to_spaces
  exact ⟨φ.pushforwardVertex⟩

/-- For every ∞-topos `X`, the unique map
`funGeometricMorphisms.{u, u + 1} X spaces.{u} ⟶ Δ[0]` is a categorical equivalence. -/
theorem IsInfinityTopos.categoricalEquivalences_toPoint_funGeometricMorphisms_spaces
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    SSet.categoricalEquivalences
      (stdSimplex.isTerminalObj₀.from
        (funGeometricMorphisms.{u, u + 1} X spaces.{u} : SSet.{u + 1})) := by
  obtain ⟨G, hG, -⟩ := exists_funGeometricMorphisms_antiequivalence hX isInfinityTopos_spaces.{u}
  have hOpEq : SSet.categoricalEquivalences
      (SSet.opFunctor.map (stdSimplex.isTerminalObj₀.from
        (funInverseImages.{u, u + 1} spaces.{u} X : SSet.{u + 1}))) :=
    (SSet.categoricalEquivalences_op_iff _).2
      hX.categoricalEquivalences_toPoint_funInverseImages_spaces
  let eOpPt : (Δ[0] : SSet.{u + 1}).op ≅ (Δ[0] : SSet.{u + 1}) :=
    (isTerminalOpOfIsTerminal stdSimplex.isTerminalObj₀).uniqueUpToIso stdSimplex.isTerminalObj₀
  have hComp : stdSimplex.isTerminalObj₀.from
      (funGeometricMorphisms.{u, u + 1} X spaces.{u} : SSet.{u + 1}) =
      G ≫ SSet.opFunctor.map (stdSimplex.isTerminalObj₀.from _) ≫ eOpPt.hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hComp]
  exact SSet.categoricalEquivalences.comp_mem _ _ hG
    (SSet.categoricalEquivalences.comp_mem _ _ hOpEq
      (SSet.categoricalEquivalences.of_isIso eOpPt.hom))

/-- **HTT Proposition 6.3.4.1 (Kan complex part for `Fun_*(X, 𝒮)`).**
For every ∞-topos `X`, `funGeometricMorphisms.{u, u + 1} X spaces.{u}` is a Kan complex. -/
theorem IsInfinityTopos.kanComplex_funGeometricMorphisms_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (funGeometricMorphisms.{u, u + 1} X spaces.{u} : SSet.{u + 1}).KanComplex := by
  have : (funGeometricMorphisms.{u, u + 1} X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    isInfinityTopos_spaces.{u}.quasicategory_funGeometricMorphisms X
  exact (kanComplex_and_trivialKan_of_categoricalEquivalences_toPoint
    hX.categoricalEquivalences_toPoint_funGeometricMorphisms_spaces).1

/-- **HTT Proposition 6.3.4.1 (contractibility of `Fun_*(X, 𝒮)`).**
For every ∞-topos `X`, the terminal projection from
`funGeometricMorphisms.{u, u + 1} X spaces.{u}` is a trivial Kan fibration. -/
theorem IsInfinityTopos.trivialKanFibrations_terminal_from_funGeometricMorphisms_spaces
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    trivialKanFibrations
      (terminal.from (funGeometricMorphisms.{u, u + 1} X spaces.{u} : SSet.{u + 1})) := by
  have : (funGeometricMorphisms.{u, u + 1} X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    isInfinityTopos_spaces.{u}.quasicategory_funGeometricMorphisms X
  exact (kanComplex_and_trivialKan_of_categoricalEquivalences_toPoint
    hX.categoricalEquivalences_toPoint_funGeometricMorphisms_spaces).2

/-- For every ∞-topos `X`, the unique map
`funGeometricMorphisms.{u, u + 1} X spaces.{u} ⟶ Δ[0]` is a trivial Kan fibration. -/
theorem IsInfinityTopos.trivialKanFibrations_toPoint_funGeometricMorphisms_spaces
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    trivialKanFibrations
      (stdSimplex.isTerminalObj₀.from
        (funGeometricMorphisms.{u, u + 1} X spaces.{u} : SSet.{u + 1})) :=
  trivialKanFibrations_toPoint_iff_terminal.2
    hX.trivialKanFibrations_terminal_from_funGeometricMorphisms_spaces

/-- For every ∞-topos `X`, `funGeometricMorphisms.{u, u + 1} X spaces.{u}` is weakly
contractible. -/
theorem IsInfinityTopos.isWeaklyContractible_funGeometricMorphisms_spaces
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    IsWeaklyContractible (funGeometricMorphisms.{u, u + 1} X spaces.{u} : SSet.{u + 1}) := by
  have := hX.kanComplex_funGeometricMorphisms_spaces
  exact isWeaklyContractible_of_trivialKanFibrations_terminal
    hX.trivialKanFibrations_terminal_from_funGeometricMorphisms_spaces

open SSet.modelCategoryQuillen in
/-- `ClosedComplementSubtopos.geometricMorphisms X spaces.{u}` is a Kan complex for every ∞-topos
`X`. -/
theorem IsInfinityTopos.kanComplex_closedComplementGeometricMorphisms_spaces {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (ClosedComplementSubtopos.geometricMorphisms X spaces.{u} : SSet.{u + 1}).KanComplex := by
  have := hX.kanComplex_funGeometricMorphisms_spaces
  exact HomotopicalAlgebra.isFibrant_of_fibration
    (funGeometricMorphismsIsoClosedComplement hX isInfinityTopos_spaces.{u}).inv

/-- The terminal projection from `ClosedComplementSubtopos.geometricMorphisms X spaces.{u}` is a
trivial Kan fibration for every ∞-topos `X`. -/
theorem IsInfinityTopos.trivialKanFibrations_terminal_from_closedComplementGeometricMorphisms_spaces
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    trivialKanFibrations
      (terminal.from
        (ClosedComplementSubtopos.geometricMorphisms X spaces.{u} : SSet.{u + 1})) := by
  let e := funGeometricMorphismsIsoClosedComplement hX isInfinityTopos_spaces.{u}
  let arrIso : Arrow.mk
      (terminal.from
        (ClosedComplementSubtopos.geometricMorphisms X spaces.{u} : SSet.{u + 1})) ≅
      Arrow.mk (terminal.from (funGeometricMorphisms.{u, u + 1} X spaces.{u} : SSet.{u + 1})) :=
    Arrow.isoMk e.symm (Iso.refl _) (terminalIsTerminal.hom_ext _ _)
  exact (trivialKanFibrations.arrow_mk_iso_iff arrIso).2
    hX.trivialKanFibrations_terminal_from_funGeometricMorphisms_spaces

/-! ### Section 4: `RTop` as a coherent nerve and finality of `spaces` in `RTop` (and `LTop`) -/

private theorem homIsoULift_app_vertex' {C D : SmallQuasicategory.{u + 1}}
    (v : (C ⟶[SSet.{u + 2}] D) _⦋0⦌) :
    (catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) v =
      ULift.up (catInfinity.coreVertex (catInfinity.homVertexEquiv C D v)) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (catInfinity.homIsoULiftEquivalenceCore_hom_comp C D) (op ⦋0⦌)) v
  rw [catInfinity.homInclusion_app_vertex] at h
  have := isIso_simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1
  have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
    (inferInstance : Mono (simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1)) (op ⦋0⦌))
  exact ULift.down_injective (Subtype.ext (congrArg ULift.down
    (hinj (h.trans (simplicialULiftExpComparison_vertex _).symm))))

/-- The simplicial subcategory of `catInfinitySimplicial.{u + 1}` spanned by ∞-topoi and direct
images of geometric morphisms (HTT Definition 6.3.1.5(1),(3)). -/
@[expose]
def rTopSubcategory : SimplicialSubcategory catInfinitySimplicial.{u + 1} where
  objs X := IsInfinityTopos.{u, u + 1} X.1
  arrows X Y f :=
    ∃ φ : GeometricMorphism.{u, u + 1} X.1 Y.1, φ.pushforward = catInfinity.homVertexEquiv X Y f
  id_mem X hX :=
    ⟨ProperGeometricMorphisms.identityGeometricMorphism hX, (homVertexEquiv_eId X).symm⟩
  comp_mem f g := by
    rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    exact ⟨φ.comp ψ, (congrArg₂ (· ≫ ·) hφ hψ).trans (homVertexEquiv_eComp f g).symm⟩
  of_edge {X Y f g} e := by
    intro hf
    exact (exists_pushforward_eq_iff_of_areHomotopic (areHomotopic_of_hom_edge e)).1 hf

/-- The simplicial category of ∞-topoi and geometric morphisms. -/
abbrev rTopSimplicial : SmallSimplicialCategory.{u + 2} :=
  rTopSubcategory.{u}.toSimplicialCategory

/-- `ProperGeometricMorphisms.rTop.{u}` coincides with the range of the coherent nerve of
`rTopSubcategory.{u}.inclusion`. -/
theorem range_nerve_rTopInclusion :
    Subcomplex.range (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion) =
      ProperGeometricMorphisms.rTop.{u} := by
  have hv (x : (largeCatInfinity.{u}) _⦋0⦌) :
      IsInfinityTopos.{u, u + 1} (ProperGeometricMorphisms.vertexCarrier x) ↔
        rTopSubcategory.{u}.objs (EnrichedFunctor.obj x (SimplicialThickening.mk (ULift.up 0))) :=
    iff_of_eq (congrArg rTopSubcategory.{u}.objs (coherentNerveVertexEquiv_eval x))
  have he (e : (largeCatInfinity.{u}) _⦋1⦌) :
      ProperGeometricMorphisms.IsGeometricMorphismEdge e ↔ rTopSubcategory.{u}.IsArrow e := by
    have h1 := rTopSubcategory.{u}.isArrow_iff (ProperGeometricMorphisms.coherentEdgeOfSimplex e)
    have hy : SSet.yonedaEquiv (ProperGeometricMorphisms.coherentEdgeOfSimplex e).val = e :=
      Equiv.apply_symm_apply SSet.yonedaEquiv e
    rw [hy] at h1
    exact h1.symm
  ext ⟨⟨n⟩⟩ σ
  refine (rTopSubcategory.{u}.mem_range_nerve_inclusion_iff σ).trans
    ⟨fun ⟨h₀, h₁⟩ ↦ ⟨fun i ↦ ?_, fun α ↦ (he _).2 (h₁ α)⟩,
      fun ⟨h₀, h₁⟩ ↦ ⟨fun i ↦ ?_, fun α ↦ (he _).1 (h₁ α)⟩⟩
  · exact (hv _).2 (h₀ (SimplicialThickening.mk (ULift.up i)))
  · exact (hv _).1 (h₀ i.as.down)

/-- **`RTop` as a coherent nerve.** The coherent nerve of `rTopSimplicial.{u}` is canonically
isomorphic to `ProperGeometricMorphisms.rTop.{u}`. -/
@[expose]
def rTopNerveIso :
    simplicialNerveFunctor.obj rTopSimplicial.{u} ≅
      (ProperGeometricMorphisms.rTop.{u} : SSet.{u + 2}) :=
  haveI := rTopSubcategory.{u}.mono_nerve_inclusion
  asIso (Subcomplex.toRange (simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion)) ≪≫
    Subcomplex.eqToIso range_nerve_rTopInclusion

@[reassoc]
theorem rTopNerveIso_hom_ι :
    rTopNerveIso.{u}.hom ≫ ProperGeometricMorphisms.rTop.{u}.ι =
      simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion :=
  rfl

private def coreInclusionOfProp (X Y : SmallQuasicategory.{u + 1})
    (P : ObjectProperty ((ihom X.1).obj Y.1).HomotopyCategory) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (fullSubcategory ((ihom X.1).obj Y.1) P : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore ((ihom X.1).obj Y.1) : SSet.{u + 1}) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map
    (equivalenceCoreMap (fullSubcategory ((ihom X.1).obj Y.1) P).ι)

private theorem mono_coreInclusionOfProp (X Y : SmallQuasicategory.{u + 1})
    (P : ObjectProperty ((ihom X.1).obj Y.1).HomotopyCategory) :
    Mono (coreInclusionOfProp X Y P) := by
  have hMonoMap : Mono (equivalenceCoreMap (fullSubcategory ((ihom X.1).obj Y.1) P).ι) := by
    have : Mono (equivalenceCoreMap (fullSubcategory ((ihom X.1).obj Y.1) P).ι ≫
        (equivalenceCore ((ihom X.1).obj Y.1)).ι) := by
      rw [equivalenceCoreMap_ι]
      exact mono_comp _ _
    exact mono_of_mono _ (equivalenceCore ((ihom X.1).obj Y.1)).ι
  rw [NatTrans.mono_iff_mono_app] at hMonoMap ⊢
  intro n
  have hn := (mono_iff_injective _).1 (hMonoMap n)
  exact (mono_iff_injective _).2 fun a b h ↦
    ULift.down_injective (hn (congrArg ULift.down h))

private theorem mem_range_coreInclusionOfProp_iff (X Y : SmallQuasicategory.{u + 1})
    (P : ObjectProperty ((ihom X.1).obj Y.1).HomotopyCategory)
    {n : SimplexCategoryᵒᵖ} (x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom X.1).obj Y.1) : SSet.{u + 1})).obj n) :
    x ∈ (Subcomplex.range (coreInclusionOfProp X Y P)).obj n ↔
      x.down.val ∈ (fullSubcategory ((ihom X.1).obj Y.1) P).obj n := by
  have := X.2
  have := Y.2
  have : ((ihom X.1).obj Y.1).Quasicategory := quasicategory_ihom _ _
  have : (fullSubcategory ((ihom X.1).obj Y.1) P : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory P
  constructor
  · rintro ⟨y, rfl⟩
    exact y.down.val.property
  · intro h
    refine ⟨ULift.up ⟨⟨x.down.val, h⟩, fun θ ↦ ?_⟩, ?_⟩
    · refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
      refine SliceClassification.isIso_homMk_of_fullSubcategory_ι ⟨P, rfl⟩ _ ?_
      exact (isIso_homMk_iff_nonempty_invStruct _).2 (x.down.property θ)
    · apply ULift.ext
      apply Subtype.ext
      rfl

private def subcatHomInclusionCore (S : SimplicialSubcategory catInfinitySimplicial.{u + 1})
    (X Y : SmallQuasicategory.{u + 1}) :
    (S.hom X Y : SSet.{u + 2}) ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore ((ihom X.1).obj Y.1) : SSet.{u + 1}) :=
  (S.hom X Y).ι ≫ (catInfinity.homIsoULiftEquivalenceCore X Y).hom

private theorem mono_subcatHomInclusionCore
    (S : SimplicialSubcategory catInfinitySimplicial.{u + 1})
    (X Y : SmallQuasicategory.{u + 1}) :
    Mono (subcatHomInclusionCore S X Y) := by
  have h1 : Mono (catInfinity.homIsoULiftEquivalenceCore X Y).hom := IsIso.mono_of_iso _
  have h2 : Mono (S.hom X Y).ι := inferInstance
  exact @mono_comp _ _ _ _ _ _ h2 _ h1

private theorem range_subcatHomInclusionCore
    (S : SimplicialSubcategory catInfinitySimplicial.{u + 1})
    (X Y : SmallQuasicategory.{u + 1})
    (P : ObjectProperty ((ihom X.1).obj Y.1).HomotopyCategory)
    (harrow : ∀ v : (X ⟶[SSet.{u + 2}] Y) _⦋0⦌,
      S.arrows X Y v ↔
        (catInfinity.coreVertex (catInfinity.homVertexEquiv X Y v)).val ∈
          (fullSubcategory ((ihom X.1).obj Y.1) P).obj (op ⦋0⦌)) :
    Subcomplex.range (subcatHomInclusionCore S X Y) =
      Subcomplex.range (coreInclusionOfProp X Y P) := by
  have key (v : (X ⟶[SSet.{u + 2}] Y) _⦋0⦌) :
      S.arrows X Y v ↔
        ((catInfinity.homIsoULiftEquivalenceCore X Y).hom.app (op ⦋0⦌) v).down.val ∈
          (fullSubcategory ((ihom X.1).obj Y.1) P).obj (op ⦋0⦌) := by
    have hv := congrArg (fun z ↦ z.down.val ∈ (fullSubcategory ((ihom X.1).obj Y.1) P).obj (op ⦋0⦌))
      (homIsoULift_app_vertex' v)
    exact (harrow v).trans (iff_of_eq hv.symm)
  have key' {n : SimplexCategoryᵒᵖ} (y : (X ⟶[SSet.{u + 2}] Y).obj n) :
      y ∈ (S.hom X Y).obj n ↔
        ((catInfinity.homIsoULiftEquivalenceCore X Y).hom.app n y).down.val ∈
          (fullSubcategory ((ihom X.1).obj Y.1) P).obj n := by
    refine forall_congr' fun i ↦ (key _).trans ?_
    have hnat := congrArg
      (fun z ↦ z.down.val ∈ (fullSubcategory ((ihom X.1).obj Y.1) P).obj (op ⦋0⦌))
      (NatTrans.naturality_apply (catInfinity.homIsoULiftEquivalenceCore X Y).hom i.op y)
    exact (iff_of_eq hnat).trans (mem_fullSubcategory_obj_zero P _)
  ext n x
  refine Iff.trans ?_ (mem_range_coreInclusionOfProp_iff X Y P x).symm
  constructor
  · rintro ⟨y, rfl⟩
    exact (key' y.val).1 y.property
  · intro h
    have hx := ConcreteCategory.congr_hom
      (congr_app (catInfinity.homIsoULiftEquivalenceCore X Y).inv_hom_id n) x
    exact ⟨⟨_, (key' ((catInfinity.homIsoULiftEquivalenceCore X Y).inv.app n x)).2
      ((congrArg
        (fun z ↦ z.down.val ∈ (fullSubcategory ((ihom X.1).obj Y.1) P).obj n) hx).mpr h)⟩, hx⟩

private def geomPushforwardProp (A B : SSet.{u + 1}) :
    ObjectProperty ((ihom A).obj B).HomotopyCategory :=
  fun x ↦ ∃ φ : GeometricMorphism.{u, u + 1} A B,
    φ.pushforward = functorSimplicialSetVertexEquiv A B (HomotopyCategory.objEquiv x)

private theorem rTop_arrows_iff_geomPushforwardProp (X Y : SmallQuasicategory.{u + 1})
    (v : (X ⟶[SSet.{u + 2}] Y) _⦋0⦌) :
    rTopSubcategory.{u}.arrows X Y v ↔
      (catInfinity.coreVertex (catInfinity.homVertexEquiv X Y v)).val ∈
        (fullSubcategory ((ihom X.1).obj Y.1) (geomPushforwardProp X.1 Y.1)).obj (op ⦋0⦌) := by
  refine Iff.trans ?_ (mem_fullSubcategory_obj_zero (geomPushforwardProp X.1 Y.1) _).symm
  change (∃ φ : GeometricMorphism.{u, u + 1} X.1 Y.1,
      φ.pushforward = catInfinity.homVertexEquiv X Y v) ↔
    ∃ φ : GeometricMorphism.{u, u + 1} X.1 Y.1,
      φ.pushforward = functorSimplicialSetVertexEquiv X.1 Y.1
        (functionSpaceVertexEquiv X.1 Y.1 (catInfinity.homVertexEquiv X Y v))
  have heq : functorSimplicialSetVertexEquiv X.1 Y.1
      (functionSpaceVertexEquiv X.1 Y.1 (catInfinity.homVertexEquiv X Y v)) =
      catInfinity.homVertexEquiv X Y v := by
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.apply_symm_apply]
  rw [heq]

private def isoOfRangeEq {A B C : SSet.{v}} (i : A ⟶ C) (j : B ⟶ C)
    (hi : Mono i) (hj : Mono j) (h : Subcomplex.range i = Subcomplex.range j) : A ≅ B :=
  letI := hi
  letI := hj
  asIso (Subcomplex.toRange i) ≪≫ Subcomplex.eqToIso h ≪≫ (asIso (Subcomplex.toRange j)).symm

/-- **Mapping spaces of `RTop`.** The enriched hom of `rTopSimplicial.{u}` from `X` to `Y` is
isomorphic to the lifted equivalence core of `funGeometricMorphisms.{u, u + 1} X Y`. -/
def rTopHomIso (X Y : rTopSimplicial.{u}) :
    (X ⟶[SSet.{u + 2}] Y) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore
          (funGeometricMorphisms.{u, u + 1} X.val.1 Y.val.1 : SSet.{u + 1}) : SSet.{u + 1}) :=
  isoOfRangeEq
    (subcatHomInclusionCore rTopSubcategory.{u} X.val Y.val)
    (coreInclusionOfProp X.val Y.val (geomPushforwardProp X.val.1 Y.val.1))
    (mono_subcatHomInclusionCore rTopSubcategory.{u} X.val Y.val)
    (mono_coreInclusionOfProp X.val Y.val (geomPushforwardProp X.val.1 Y.val.1))
    (range_subcatHomInclusionCore rTopSubcategory.{u} X.val Y.val
      (geomPushforwardProp X.val.1 Y.val.1) (rTop_arrows_iff_geomPushforwardProp X.val Y.val))

/-- Every enriched hom object of `rTopSimplicial.{u}` is a Kan complex. -/
theorem kanComplex_rTopSimplicial_hom (X Y : rTopSimplicial.{u}) :
    (X ⟶[SSet.{u + 2}] Y).KanComplex := by
  have := Y.val.2
  have : (funGeometricMorphisms.{u, u + 1} X.val.1 Y.val.1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_funGeometricMorphisms X.val.1 Y.val.1
  have := equivalenceCore_kanComplex
    (funGeometricMorphisms.{u, u + 1} X.val.1 Y.val.1 : SSet.{u + 1})
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
    (equivalenceCore
      (funGeometricMorphisms.{u, u + 1} X.val.1 Y.val.1 : SSet.{u + 1}) :
      SSet.{u + 1})).KanComplex := inferInstance
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  obtain ⟨l, hl⟩ := (kanComplex_iff_hornFilling
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore
        (funGeometricMorphisms.{u, u + 1} X.val.1 Y.val.1 : SSet.{u + 1}) : SSet.{u + 1}))).1
    inferInstance n i (f ≫ (rTopHomIso X Y).hom)
  exact ⟨l ≫ (rTopHomIso X Y).inv, by
    rw [← Category.assoc, hl, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private theorem isIso_equivalenceCore_ι_of_kanComplex (K : SSet.{v}) [K.KanComplex] :
    IsIso (equivalenceCore K).ι := by
  let s : K ⟶ (equivalenceCore K : SSet.{v}) :=
    (SSet.equivalenceCoreLiftEquiv K K).symm (𝟙 K)
  have hs : s ≫ (equivalenceCore K).ι = 𝟙 K :=
    (SSet.equivalenceCoreLiftEquiv K K).apply_symm_apply (𝟙 K)
  exact ⟨s, (cancel_mono (equivalenceCore K).ι).1 (by
    rw [Category.assoc, hs, Category.id_comp, Category.comp_id]), hs⟩

private theorem weakEquivalence_toPoint_ulift_core_of_contractible {K : SSet.{u + 1}}
    [K.KanComplex] (hK : IsWeaklyContractible K) :
    simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore K : SSet.{u + 1}))) := by
  have : IsIso (equivalenceCore K).ι := isIso_equivalenceCore_ι_of_kanComplex K
  have hCore : simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from (equivalenceCore K : SSet.{u + 1})) := by
    have hfac : stdSimplex.isTerminalObj₀.from (equivalenceCore K : SSet.{u + 1}) =
        (equivalenceCore K).ι ≫ stdSimplex.isTerminalObj₀.from K :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hfac]
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences.of_isIso (equivalenceCore K).ι)).2 hK
  have hLift : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (stdSimplex.isTerminalObj₀.from (equivalenceCore K : SSet.{u + 1})))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u + 1, u + 2} _).2 hCore)
  let ePt : (SSet.uliftFunctor.{u + 2, u + 1}).obj (Δ[0] : SSet.{u + 1}) ≅ (Δ[0] : SSet.{u + 2}) :=
    (IsTerminal.ofUniqueHom
      (fun _ ↦ SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0)))
      (fun _ _ ↦ by
        ext n x
        apply ULift.ext
        exact stdSimplex.objEquiv.injective (by ext; simp))).uniqueUpToIso
      stdSimplex.isTerminalObj₀
  have hEq : stdSimplex.isTerminalObj₀.from
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore K : SSet.{u + 1})) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (stdSimplex.isTerminalObj₀.from (equivalenceCore K : SSet.{u + 1})) ≫ ePt.hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hEq, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    Functor.map_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hLift (Functor.map_isIso _ ePt.hom)

/-- The vertex of `ProperGeometricMorphisms.rTop.{u}` representing the ∞-topos `spaces.{u}`. -/
abbrev spacesRTopVertex : (ProperGeometricMorphisms.rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ProperGeometricMorphisms.toposVertex isInfinityTopos_spaces.{u}

/-- **HTT Proposition 6.3.4.1 (H-finality in `RTop`).**
The ∞-topos `spaces.{u}` is an H-final object of `ProperGeometricMorphisms.rTop.{u}`. -/
theorem isHFinal_spaces_rTop : SimplicialMap.IsHFinal spacesRTopVertex.{u} := by
  have : ∀ a b : rTopSimplicial.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    kanComplex_rTopSimplicial_hom
  let S : rTopSimplicial.{u} :=
    ⟨ProperGeometricMorphisms.toSmallQuasicategory isInfinityTopos_spaces.{u},
      isInfinityTopos_spaces.{u}⟩
  have hFinSimp : IsHFinal S := by
    refine isHFinal_of_weakEquivalence fun X ↦ ⟨stdSimplex.isTerminalObj₀.from _, ?_⟩
    have : (funGeometricMorphisms.{u, u + 1} X.val.1 spaces.{u} : SSet.{u + 1}).KanComplex :=
      X.property.kanComplex_funGeometricMorphisms_spaces
    have hCore : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (stdSimplex.isTerminalObj₀.from
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj
            (equivalenceCore
              (funGeometricMorphisms.{u, u + 1} X.val.1 spaces.{u} : SSet.{u + 1}) :
              SSet.{u + 1})))) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (weakEquivalence_toPoint_ulift_core_of_contractible
          (K := (funGeometricMorphisms.{u, u + 1} X.val.1 spaces.{u} : SSet.{u + 1}))
          X.property.isWeaklyContractible_funGeometricMorphisms_spaces)
    have hEq : stdSimplex.isTerminalObj₀.from (X ⟶[SSet.{u + 2}] S) =
        (rTopHomIso X S).hom ≫ stdSimplex.isTerminalObj₀.from _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      Functor.map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ (rTopHomIso X S).hom) hCore
  let v₀ : (simplicialNerveFunctor.obj rTopSimplicial.{u}) _⦋0⦌ :=
    (coherentNerveVertexEquiv rTopSimplicial.{u}).symm S
  have hFinNerve : SimplicialMap.IsHFinal v₀ :=
    (isHFinal_iff_isHFinal_coherentNerve rTopSimplicial.{u} S).1 hFinSimp
  have hvEq : rTopNerveIso.{u}.hom.app (op ⦋0⦌) v₀ = spacesRTopVertex.{u} := by
    apply Subtype.ext
    apply catInfinity.vertexEquiv.{u + 1}.injective
    have hL : catInfinity.vertexEquiv.{u + 1} (rTopNerveIso.{u}.hom.app (op ⦋0⦌) v₀).val =
        ProperGeometricMorphisms.toSmallQuasicategory isInfinityTopos_spaces.{u} := by
      change coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}
        ((simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion).app (op ⦋0⦌) v₀) = _
      rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
      rfl
    exact hL.trans (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm
  rw [← hvEq]
  exact (SimplicialMap.isHFinal_iff_of_iso rTopNerveIso.{u} v₀).2 hFinNerve

/-- **HTT Proposition 6.3.4.1 (strong finality in `RTop`).**
The ∞-topos `spaces.{u}` is a final object of the ∞-category `ProperGeometricMorphisms.rTop.{u}`
of ∞-topoi and geometric morphisms. -/
theorem isFinal_spaces_rTop :
    IsFinal (ProperGeometricMorphisms.rTop.{u} : SSet.{u + 2}) spacesRTopVertex.{u} :=
  (SimplicialMap.isHFinal_iff_isFinal spacesRTopVertex.{u}).1 isHFinal_spaces_rTop.{u}

/-- Every right mapping space into `spacesRTopVertex.{u}` in `ProperGeometricMorphisms.rTop.{u}`
has a trivial Kan fibration to the terminal object. -/
theorem trivialKanFibrations_terminal_from_rightMappingSpace_rTop_spaces
    (x : (ProperGeometricMorphisms.rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    trivialKanFibrations (terminal.from (rightMappingSpace x spacesRTopVertex.{u})) :=
  (trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace
    spacesRTopVertex.{u}).1
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection
      spacesRTopVertex.{u}).1 isFinal_spaces_rTop.{u}) x

/-- The vertex of `LTop.{u}` representing the ∞-topos `spaces.{u}`. -/
abbrev spacesLTopVertex : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨catInfinity.vertexEquiv.{u + 1}.symm ⟨spaces.{u}, inferInstance⟩,
    (mem_LTop_vertex_iff _).2 (by
      rw [Equiv.apply_symm_apply]
      exact isInfinityTopos_spaces.{u})⟩

/-- **Dual of HTT Proposition 6.3.4.1 (H-initiality in `LTop`).**
The ∞-topos `spaces.{u}` is an H-initial object of `LTop.{u}`. -/
theorem isHInitial_spaces_LTop : SimplicialMap.IsHInitial spacesLTopVertex.{u} := by
  have : ∀ a b : lTopSimplicial.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    kanComplex_lTopSimplicial_hom
  let S : lTopSimplicial.{u} := ⟨⟨spaces.{u}, inferInstance⟩, isInfinityTopos_spaces.{u}⟩
  have hInitSimp : IsHInitial S := by
    refine isHInitial_of_weakEquivalence fun Z ↦ ⟨stdSimplex.isTerminalObj₀.from _, ?_⟩
    have : (inverseImageFunctors spaces.{u} Z.val.1 : SSet.{u + 1}).KanComplex :=
      Z.property.kanComplex_inverseImageFunctors_spaces
    have hContr : IsWeaklyContractible
        (inverseImageFunctors spaces.{u} Z.val.1 : SSet.{u + 1}) :=
      isWeaklyContractible_of_trivialKanFibrations_terminal
        Z.property.trivialKanFibrations_terminal_from_inverseImageFunctors_spaces
    have hCore : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (stdSimplex.isTerminalObj₀.from
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj
            (inverseImageCore spaces.{u} Z.val.1)))) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (weakEquivalence_toPoint_ulift_core_of_contractible
          (K := (inverseImageFunctors spaces.{u} Z.val.1 : SSet.{u + 1})) hContr)
    have hEq : stdSimplex.isTerminalObj₀.from (S ⟶[SSet.{u + 2}] Z) =
        (lTopHomIso S Z).hom ≫ stdSimplex.isTerminalObj₀.from _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      Functor.map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ (lTopHomIso S Z).hom) hCore
  let v₀ : (simplicialNerveFunctor.obj lTopSimplicial.{u}) _⦋0⦌ :=
    (coherentNerveVertexEquiv lTopSimplicial.{u}).symm S
  have hInitNerve : SimplicialMap.IsHInitial v₀ :=
    (isHInitial_iff_isHInitial_coherentNerve lTopSimplicial.{u} S).1 hInitSimp
  have hvEq : lTopNerveIso.{u}.hom.app (op ⦋0⦌) v₀ = spacesLTopVertex.{u} := by
    apply Subtype.ext
    apply catInfinity.vertexEquiv.{u + 1}.injective
    have hL : catInfinity.vertexEquiv.{u + 1} (lTopNerveIso.{u}.hom.app (op ⦋0⦌) v₀).val =
        (⟨spaces.{u}, inferInstance⟩ : SmallQuasicategory.{u + 1}) := by
      change coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}
        ((simplicialNerveFunctor.map lTopSubcategory.{u}.inclusion).app (op ⦋0⦌) v₀) = _
      rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
      rfl
    exact hL.trans (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm
  rw [← hvEq]
  exact (SimplicialMap.isHInitial_iff_of_iso lTopNerveIso.{u} v₀).2 hInitNerve

/-- **Dual of HTT Proposition 6.3.4.1 (strong initiality in `LTop`).**
The ∞-topos `spaces.{u}` is an initial object of the ∞-category `LTop.{u}` of ∞-topoi and inverse
image functors. -/
theorem isInitial_spaces_LTop : IsInitial (LTop.{u} : SSet.{u + 2}) spacesLTopVertex.{u} :=
  (SimplicialMap.isHInitial_iff_isInitial spacesLTopVertex.{u}).1 isHInitial_spaces_LTop.{u}

/-- Every left mapping space out of `spacesLTopVertex.{u}` in `LTop.{u}` has a trivial Kan
fibration to the terminal object. -/
theorem trivialKanFibrations_terminal_from_leftMappingSpace_LTop_spaces
    (y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    trivialKanFibrations (terminal.from (leftMappingSpace spacesLTopVertex.{u} y)) :=
  (isInitial_iff_trivialKanFibrations_leftMappingSpace spacesLTopVertex.{u}).1
    isInitial_spaces_LTop.{u} y

end

end HigherToposTheory
